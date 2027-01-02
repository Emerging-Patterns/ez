# mkDocCheck over a small project, then over the same project broken one way at
# a time: each broken one must fail, and say what ./docs leads one to expect at
# the line of the document it is on. ./docs holds the ledger and the
# documents. Its program is a string here for the reason named.nix gives.
{ pkgs, mkDocCheck }:

let
  lib = pkgs.lib;

  main = builtins.toFile "main.bend" ''
    # what ./docs documents
    import Base

    def double(n: U32) -> U32:
      (n * 2 : U32)

    @unsafe def spin(n: Nat) -> Nat:
      spin(n)

    @unsafe def lie(n: Nat) -> {(1 : U32) == 2 : U32}:
      lie(n)
  '';

  # the check over ./docs with the shell lines `edit` run in it first
  docs = name: edit: mkDocCheck {
    name = "docs-${name}";
    src = pkgs.runCommand "docs-${name}-src" { } ''
      cp -r ${./docs} $out
      chmod -R u+w $out
      cd $out
      cp ${main} main.bend
      ${edit}
    '';
    bendLib = pkgs.emptyDirectory;
    paths = [ "README.md" "docs" ];
  };

  broken = {
    # the README calls a function that is not there
    typo = {
      edit = "sed -i 's/D.double(2)/D.duoble(2)/' README.md";
      says = [ "observed : D.duoble" "--> README.md:10:3" ];
    };
    # the code changed and the documents did not
    renamed = {
      edit = "sed -i 's/def double/def twice/' main.bend";
      says = [ "observed : D.double" "--> README.md:10:3" "--> docs/reference.md:12:" ];
    };
    changed = {
      edit = "sed -i 's/n \\* 2/n * 3/' main.bend";
      says = [ "Location: eight_of_one" "--> docs/reference.md:19:3" ];
    };
    # a real error in a program that also reaches unsafe code
    beside-unsafe = {
      edit = "sed -i 's/D.spin(0n)/D.spin(\"0\")/' README.md";
      says = [ "observed : String" "--> README.md:19:" ];
    };
    # a claim whose proof is an @unsafe def proves nothing
    unproved = {
      edit = ''
        sed -i -e 's/{eight(1) == 8 : U32}/{(1 : U32) == 2 : U32}/' -e 's/^  {==}/  D.lie(0n)/' docs/reference.md
      '';
      says = [ "docs/reference.md: proved only by unsafe or foreign code: eight_of_one" ];
    };
    # nothing to check is not a pass
    untagged = {
      edit = "rm -r docs; mkdir docs; sed -i 's/^```bend/```/' README.md";
      says = [ "no bend block in: README.md docs" ];
    };
  };

  fails = name: { edit, says }:
    let failed = pkgs.testers.testBuildFailure (docs name edit); in
    lib.concatMapStrings (text: ''
      grep -qF -- ${lib.escapeShellArg text} ${failed}/testBuildFailure.log || {
        echo ${lib.escapeShellArg "docs-${name} did not say: ${text}"}
        cat ${failed}/testBuildFailure.log
        exit 1
      }
    '') says;
in
pkgs.runCommand "docs" { passes = docs "clean" ""; } ''
  ${lib.concatStrings (lib.mapAttrsToList fails broken)}
  echo ok > $out
''
