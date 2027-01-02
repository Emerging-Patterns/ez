# Package builds and checks for a Bend flake. Taken from `lib.${system}`.
#
#   ez = inputs.ez.lib.${system};
#   bolt = ez.toolPackage { name = "bolt"; inherit src; };
#   lint = ez.mkLint { src = self; };
{ pkgs, bend ? null, doccmd ? throw "mkDocCheck needs doccmd" }:

let
  lib = pkgs.lib;
  llvm = pkgs.llvmPackages_19;

  platform = pkgs.stdenv.hostPlatform;

  # The C compiler `bend -o` runs in a build: clang 19 for this system.
  cc = llvm.clang;

  # The system's dynamic linker, which a binary bend-cc links on Linux names.
  systemLoader = {
    x86_64 = "/lib64/ld-linux-x86-64.so.2";
    aarch64 = "/lib/ld-linux-aarch64.so.1";
  }.${platform.parsed.cpu.name} or (throw "bend-cc: no system dynamic linker known for ${platform.system}");

  # CC for a shell. On Linux, clang 19 unwrapped, with the system's ld and
  # dynamic linker, so a GPU build can still load the system libstdc++. On
  # macOS, clang 19 with the SDK nixpkgs builds with.
  bend-cc =
    if platform.isLinux then
      pkgs.writeShellScriptBin "bend-cc" ''
        exec ${llvm.clang-unwrapped}/bin/clang \
          -resource-dir ${llvm.clang}/resource-root \
          --ld-path=/usr/bin/ld \
          -Wl,--dynamic-linker=${systemLoader} "$@"
      ''
    else
      pkgs.writeShellScriptBin "bend-cc" ''
        exec ${cc}/bin/clang "$@"
      '';

  # An ez.lock.toml as a BEND_LIB store path.
  bendLib = lock: pkgs.callPackage ./bend-lib.nix { } lock;

  nonEmpty = v: v != null && v != "";

  ledger = src:
    let doc = builtins.fromTOML (builtins.readFile (src + "/ez.toml"));
    in doc.package or { };

  # The file `bend -o` builds: `bin` when the ledger names one, otherwise
  # `entry`, otherwise `main.bend`. `entry` here is that file, overridden.
  builtFile = src: entry:
    let pkg = ledger src; in
    if nonEmpty entry then entry
    else if nonEmpty (pkg.bin or "") then pkg.bin
    else if nonEmpty (pkg.entry or "") then pkg.entry
    else "main.bend";

  pkgName = src: pname:
    let pkg = ledger src; in
    if nonEmpty pname then pname
    else if nonEmpty (pkg.name or "") then pkg.name
    else "app";

  pkgVersion = src: version:
    let pkg = ledger src; in
    if nonEmpty version then version
    else if nonEmpty (toString (pkg.version or "")) then toString pkg.version
    else "0.1.0";

  # An explicit lock, or src/ez.lock.toml when that file is in the tree.
  lockOf = src: lock:
    if lock != null then lock
    else if builtins.pathExists (src + "/ez.lock.toml") then src + "/ez.lock.toml"
    else null;

  bendLibOf = src: lock:
    let file = lockOf src lock; in
    if file == null then null else bendLib file;

  # An explicit BEND_LIB store path wins. Otherwise the tree of `lock`, or of
  # src/ez.lock.toml when that file is present. Otherwise null, and BEND_LIB
  # is unset.
  bendLibFor = given: src: lock:
    if given != null then given else bendLibOf src lock;

  withBendLib = tree: attrs:
    attrs // lib.optionalAttrs (tree != null) { BEND_LIB = tree; };

  defaultBend = bend;

  # The words that hand a compiled program's runtime its options. bend 2.0.38
  # reads them only between `+RTS` and `-RTS`, and hands any other word to the
  # program; earlier bends took `--threads` and `--gpu` anywhere on the line.
  # A bend with no version is taken as the older kind.
  rtsFlags = b: flags:
    if b != null && lib.versionAtLeast (b.version or "0") "2.0.38"
    then [ "+RTS" ] ++ flags ++ [ "-RTS" ]
    else flags;

  lockDoc = src: lock:
    let file = lockOf src lock; in
    if file == null then { } else builtins.fromTOML (builtins.readFile file);

  # The `[tools.<name>]` table of a lock, or null when the lock has none.
  toolPin = src: lock: name:
    (lockDoc src lock).tools.${name} or null;

  # `bin` when the pin names one, otherwise `entry`, otherwise null so
  # mkPackage reads the tool's own ledger.
  toolFile = pin:
    let
      bin = pin.bin or "";
      entry = pin.entry or "";
    in
    if bin != "" then bin else if entry != "" then entry else null;

  # The version a hub name ends in: `1.90.0.0` of `bolt@1.90.0.0`.
  hubVersion = nv: lib.last (lib.splitString "@" nv);

  # What mkPackage takes for a tool pinned by a hub name: the package the lock
  # gives the name, out of a tree of the packages `[closures]` lists for it,
  # as `ez tool run` builds it (laws/HubToolBuiltFromLock.bend). Each package
  # is fetched from the hub. A published package holds no ez.toml, so the pin
  # says its version and its file. Reading either from the tree would build it
  # during evaluation.
  hubTool = src: lock: name: nv:
    let
      doc = lockDoc src lock;
      missing = throw "ez.lock.toml names no package for tools.${name}: ${nv}; run ez lock";
      hash = (doc.names or { }).${nv} or missing;
      closure = (doc.closures or { }).${nv} or missing;
      tree = pkgs.callPackage ./bend-lib.nix { only = lib.splitString " " closure; } (lockOf src lock);
    in {
      src = "${tree}/${hash}";
      bendLib = tree;
      version = hubVersion nv;
      entry = "main.bend";
    };

  # The checkout `fetchgit` rebuilds from the pin. `root` is the directory
  # inside it the tool's paths are written from. Submodules are not fetched,
  # since ez weighs the checkout without them.
  toolSrc = pin:
    let
      fetched = pkgs.fetchgit {
        url = pin.git;
        rev = pin.rev;
        fetchSubmodules = false;
        hash = pin.narHash;
      };
      root = pin.root or ".";
    in
    if root == "." || root == "" then fetched else fetched + "/${root}";

  copyTree = src: body: ''
    cp -r ${src} src
    chmod -R u+w src
    cd src
    ${body}
    echo ok > $out
  '';

  # bend, then extraPath, on PATH. Each wrapFlags entry is one argument.
  wrapArgs = bend: extraPath: wrapFlags: wrapEnv: defaultWrapEnv:
    lib.concatStringsSep " " (
      [
        "--prefix" "PATH" ":"
        (lib.escapeShellArg (lib.makeBinPath ([ bend ] ++ extraPath)))
      ]
      ++ map (flag: "--add-flag ${lib.escapeShellArg flag}") wrapFlags
      ++ lib.mapAttrsToList (n: v:
        "--set ${lib.escapeShellArg n} ${lib.escapeShellArg (toString v)}") wrapEnv
      ++ lib.mapAttrsToList (n: v:
        "--set-default ${lib.escapeShellArg n} ${lib.escapeShellArg (toString v)}") defaultWrapEnv
    );
in
rec {
  inherit bend-cc bendLib rtsFlags cc;

  # Build the program the ledger names and wrap it onto $out/bin/<pname>.
  # PATH starts with bend. wrapFlags are appended. wrapEnv is `--set`;
  # defaultWrapEnv is `--set-default`. extraPath is appended to that PATH.
  # extraInstall runs after the wrap (a second binary, for one). `bend -o`
  # compiles with `cc`, clang 19 for this system, as CC. `bendLib` is BEND_LIB
  # as in mkProofs.
  mkPackage = {
    bend,
    src,
    wrapFlags ? [ ],
    pname ? null,
    version ? null,
    entry ? null,
    lock ? null,
    bendLib ? null,
    wrapEnv ? { },
    defaultWrapEnv ? { },
    extraPath ? [ ],
    nativeBuildInputs ? [ ],
    meta ? { },
    extraInstall ? "",
  }:
    let
      name = pkgName src pname;
      ver = pkgVersion src version;
      file = builtFile src entry;
      tree = bendLibFor bendLib src lock;
    in
    pkgs.stdenv.mkDerivation (withBendLib tree {
      pname = name;
      version = ver;
      inherit src;
      nativeBuildInputs = [ bend ] ++ nativeBuildInputs ++ [ pkgs.makeWrapper ];
      meta = { mainProgram = name; } // meta;
      buildPhase = ''
        export CC=${cc}/bin/clang
        bend ${lib.escapeShellArg file} -o ${lib.escapeShellArg "${name}.bin"}
      '';
      installPhase = ''
        mkdir -p $out/bin
        cp ${lib.escapeShellArg "${name}.bin"} "$out/bin/${name}"
        wrapProgram "$out/bin/${name}" ${wrapArgs bend extraPath wrapFlags wrapEnv defaultWrapEnv}
        ${extraInstall}
      '';
    });

  # `ez prove` in a writable copy of src: `bend` on every PROOF.bend, passing
  # only when each one's first line is `ALL PROOFS CHECK`, the verdict bend
  # 2.0.32 and later print. The bend it runs is the one `ez` is wrapped with,
  # not the caller's. It takes no flags.
  # `lock` is an explicit lock path, as in mkPackage. `bendLib`, when non-null,
  # is the store path used as BEND_LIB. Precedence: `bendLib`, else
  # `bendLibOf src lock`, else no BEND_LIB.
  #
  #   checks.${system}.proofs = inputs.ez.lib.${system}.mkProofs {
  #     ez = inputs.ez.packages.${system}.default;
  #     src = self;
  #     name = "…-proofs";
  #   };
  mkProofs = {
    ez,
    src,
    name ? "proofs",
    lock ? null,
    bendLib ? null,
    # accepted and ignored: they were `ez test`'s flags and budget, and a
    # caller written against the old signature still evaluates
    extraFlags ? [ ],
    deadline ? null,
  }:
    pkgs.runCommand name
      (withBendLib (bendLibFor bendLib src lock) {
        nativeBuildInputs = [ ez ];
      })
      (copyTree src "ez prove");

  # A locked `[tools.<name>]` built with mkPackage, from the pinned rev or from
  # the hub package its `hub` names. `bend` defaults to the
  # one this lib was imported with. The derivation's name is the pin's name.
  toolPackage = {
    name,
    src,
    bend ? defaultBend,
    lock ? null,
    wrapFlags ? [ ],
    version ? null,
    entry ? null,
    extraPath ? [ ],
    nativeBuildInputs ? [ llvm.clang ],
    wrapEnv ? { },
    defaultWrapEnv ? { },
    meta ? { },
    extraInstall ? "",
  }:
    let
      pin = toolPin src lock name;
      file = if entry != null then entry else if pin == null then null else toolFile pin;
      hub = if pin ? hub then hubTool src lock name pin.hub else null;
      from =
        if hub == null then { src = toolSrc pin; inherit version; entry = file; }
        else hub // {
          version = if version != null then version else hub.version;
          entry = if file != null then file else hub.entry;
        };
    in
    if pin == null then
      throw "ez.lock.toml has no [tools.${name}]"
    else if bend == null then
      throw "toolPackage needs bend to build ${name}"
    else mkPackage ({
      inherit bend wrapFlags extraPath nativeBuildInputs wrapEnv
        defaultWrapEnv meta extraInstall;
      pname = name;
    } // from);

  # Every locked tool, in the order the lock names them.
  devPackages = src:
    map (name: toolPackage { inherit name src; })
      (builtins.attrNames ((lockDoc src null).tools or { }));

  # The words after `bolt` that lint a tree, for a `[tools.bolt]` pin. bolt
  # 1.65.0 took ruff's shape: `bolt check` lints and bare `bolt` prints its
  # usage and exits 2. Before it, bare `bolt` linted and `bolt check` ran
  # Bend's type checker on the files it was given. A pin whose `tag` or `hub`
  # names a version before 1.65.0 gets bare `bolt`; any other pin, one with
  # neither included, gets `bolt check`.
  lintArgs = pin:
    let
      tag =
        if pin == null then ""
        else if pin ? hub then hubVersion pin.hub
        else toString (pin.tag or "");
      ver = lib.removePrefix "v" tag;
      known = builtins.match "[0-9]+(\\.[0-9]+)*" ver != null;
    in
    if known && lib.versionOlder ver "1.65.0" then [ ] else [ "check" ];

  # `bolt check` in a writable copy of src: bolt's lint over the tree. Pass
  # `bolt` to use that derivation. Otherwise bolt is built from `[tools.bolt]`
  # in the lock with `bend`, and wrapped to run with the GPU off: `+RTS --gpu
  # off -RTS` on bend 2.0.38 and later, `--gpu off` on an older bend.
  # `args` are the words after `bolt`. By default they come from the pin, as
  # lintArgs says, so a lock that pins a bolt before 1.65.0 runs bare `bolt`;
  # with an explicit `bolt` they are `check`, and a caller passing an older
  # bolt passes `args = [ ]`.
  # `lock` and `bendLib` match mkProofs: an explicit `bendLib` is BEND_LIB,
  # else the lock's tree, else no BEND_LIB.
  mkLint = {
    bolt ? null,
    src,
    bend ? defaultBend,
    name ? "lint",
    lock ? null,
    bendLib ? null,
    args ? null,
  }:
    let
      boltPkg =
        if bolt != null then bolt
        else toolPackage {
          name = "bolt";
          inherit src bend lock;
          wrapFlags = rtsFlags bend [ "--gpu" "off" ];
        };
      words =
        if args != null then args
        else if bolt != null then [ "check" ]
        else lintArgs (toolPin src lock "bolt");
    in
    pkgs.runCommand name
      (withBendLib (bendLibFor bendLib src lock) {
        nativeBuildInputs = [ boltPkg ];
      })
      (copyTree src (lib.escapeShellArgs ([ "bolt" ] ++ words)));

  # Every `bend` code block of the documents, each checked as a program of its
  # own with `bend --check-only` in a copy of src: doccmd hands the blocks to
  # ./bend-doc.py, which reads an import of the documented package from that
  # copy. An error names the document's line. `paths` are files and directories
  # under src; by default README.md and docs/, whichever src has. A check that
  # finds no block to check fails. `bend`, `lock` and `bendLib` are as in
  # mkLint.
  mkDocCheck = {
    src,
    bend ? defaultBend,
    name ? "docs",
    lock ? null,
    bendLib ? null,
    paths ? builtins.filter (p: builtins.pathExists (src + "/${p}")) [ "README.md" "docs" ],
  }:
    pkgs.runCommand name
      (withBendLib (bendLibFor bendLib src lock) {
        nativeBuildInputs = [ bend pkgs.python3 doccmd ];
      })
      (copyTree src ''
        export HOME=$TMPDIR/home
        mkdir -p "$HOME"
        doccmd --language bend --command "python3 ${./bend-doc.py}" \
          --temporary-file-extension .bend --markdown-extension .md --myst-extension . \
          --no-write-to-file --no-respect-gitignore --continue-on-error --use-pty no \
          --example-workers "$NIX_BUILD_CORES" --verbose \
          ${lib.escapeShellArgs paths} 2>&1 | tee "$TMPDIR/said"
        grep -q "on code block at" "$TMPDIR/said" || {
          echo "no bend block in: ${toString paths}"
          exit 1
        }
      '');

  # ez's own repo as a fresh clone would have it, with no network: the
  # tracked files of src in a new git repo, the lock's BEND_LIB copied into
  # .ez/lib, then the README's steps. `sh bootstrap.sh` must fetch nothing and
  # leave .ez/lib as nix built it, `bend <bin> -o bin/<name>.bin` must build,
  # and that binary's `lock`, with ez.lock.toml deleted, must write the
  # committed lock back byte for byte. `bendLib` is BEND_LIB as in mkProofs;
  # nativeBuildInputs is the C toolchain `bend -o` uses, as in toolPackage.
  # `after` lists derivations this check waits for. Its build is a full
  # compile of the project, so a flake whose own package is a check passes
  # that package here to keep the two compiles from running side by side.
  mkFresh = {
    src,
    bend ? defaultBend,
    name ? "fresh",
    bendLib ? null,
    nativeBuildInputs ? [ llvm.clang ],
    after ? [ ],
  }:
    let
      tree = bendLibFor bendLib src null;
      file = builtFile src null;
      bin = "bin/${pkgName src null}.bin";
    in
    if tree == null then
      throw "mkFresh needs src/ez.lock.toml or a bendLib"
    else
      pkgs.runCommand name {
        nativeBuildInputs = [ bend pkgs.git ] ++ nativeBuildInputs;
        inherit after;
      } ''
        export HOME=$TMPDIR/home CC=${cc}/bin/clang
        mkdir -p "$HOME"
        cp -r ${src} src
        chmod -R u+w src
        cd src
        # a clone: every tracked file, in the index `ez lock` lists roots from
        git init -q
        git add -A
        mkdir -p .ez
        cp -r ${tree} .ez/lib
        chmod -R u+w .ez/lib
        # every manifest already matches, so bootstrap fetches and changes nothing
        sh bootstrap.sh 2> bootstrap.err || { cat bootstrap.err; exit 1; }
        if [ -s bootstrap.err ]; then
          echo "bootstrap.sh fetched, but ${tree} already had every package:"
          cat bootstrap.err
          exit 1
        fi
        diff -r ${tree} .ez/lib
        # the README's build
        mkdir -p bin
        BEND_LIB=$PWD/.ez/lib bend ${lib.escapeShellArg file} -o ${lib.escapeShellArg bin}
        # the lock again, from the committed inputs alone. Every git pin's
        # tree is already under BEND_LIB, so nothing is fetched for it. A hub
        # package is content `ez lock` takes from the hub, verified by its
        # hash, and the sandbox has no network, so a lock that records one is
        # not rewritten here: its reproduction is left to `ez lock` run where
        # the hub answers.
        if grep -q '^kind = "hub"$' ez.lock.toml; then
          echo "fresh: the lock records hub packages; not relocked offline"
        else
          rm ez.lock.toml
          BEND_LIB=$PWD/.ez/lib ${lib.escapeShellArg "./${bin}"} lock
          cmp ${src}/ez.lock.toml ez.lock.toml || {
            diff -u ${src}/ez.lock.toml ez.lock.toml
            exit 1
          }
        fi
        echo ok > $out
      '';

  # CC=bend-cc and BEND_LIB=$PWD/.ez/lib. bend-cc belongs in packages.
  # `src`, when set, puts every locked `[tools.*]` on PATH.
  # extraHook runs after those exports.
  mkShell = { packages, extraHook ? "", src ? null }:
    pkgs.mkShellNoCC {
      packages = packages ++ (if src == null then [ ] else devPackages src);
      shellHook = ''
        export CC=bend-cc
        export BEND_LIB=$PWD/.ez/lib
        ${extraHook}
      '';
    };
}
