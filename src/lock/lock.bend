# lock/lock: the lock document. What a package is (its source and its files),
# where the ledger says each package comes from, the imports a package's
# sources name, and the text of ez.lock.toml, written and read back. Nix reads
# the lock and fetches each file as a fixed-output derivation, so `bend` never
# touches the network inside the sandbox.
#
# A package resolves from the hub, or, when it was vendored from a repo that
# never published, from the git rev recorded for it. Both end up as the same
# BEND_LIB tree. ez.toml is the only record of where a package comes from.
#
# Everything here is pure. Deciding the lock is lock/plan.bend's, over the
# World lock/world.bend describes, and reading and writing are
# lock/run.bend's. `ez fetch` reads a lock back in fetch/plan.bend.
#
# Trusted, not proved: a `<name>@<version>` the hub answered once names the
# same hash forever. The hub never moves a name once it is taken, so a name
# is resolved once and pinned in the lock. The package it names is still
# checked against its hash (laws/FetchLaysTheLock.bend).
#
# Trusted, not proved: parsing a rendered lock yields the packages, hub,
# names and tools that were rendered. The lock is written as eztoml's
# `render` of the document ez assembles (`T.normal`, toml/toml.bend) and
# read through eztoml's `parse`, so it reads back when eztoml's round trip
# holds (trusted in toml/toml.bend). ez still writes no lock that
# `lockable.named` refuses: `lockable` refuses a hash, key or value holding
# `"`, `\` or a newline, a hash written twice, and a file path holding `=`.
# eztoml escapes strings and reads a quoted key whole, so these refusals are
# no longer needed for eztoml; they are kept for `bootstrap.sh`, whose awk
# cuts a pair at its first `=` and reads no escape. What the lock records is
# the packages in hash order with each one's files in path order and each
# once, each tool pin without `vendor`, and the names in name order and each
# once. Until ez moved to eztoml 0.4 this was proved against the v0.1.0
# reader (`lock_reads_back` and its tools, names and hub laws); the
# maintainer chose to move ahead of eztoml's proofs, and those laws went
# with the reader they unfolded.
import Base
import ../toml/toml.bend as T
import ../ledger/manifest.bend as M
import ../pkg/pkg.bend as K

# where a package's bytes come from. A hub package needs nothing else; a git
# one pins a commit, the entry its hash was computed from, the directory
# inside the checkout its paths are written from, and the NAR hash nix
# rebuilds it by. A workspace member's (laws/WorkspaceMemberDependency.bend)
# is the committed tree: the directory, from the workspace root, its paths
# are written from, and its entry there.
type Src is Data:
  Hub{}
  Git{url: String, rev: String, entry: String, root: String, nar: String, tag: String}
  Member{path: String, entry: String}

# a package the lock records
type Pack is Data:
  Pack{hash: String, src: Src, files: List<&2, K.Item>}

# a package's origin, as the ledger records it
type Origin is Data:
  Origin{hash: String, src: Src}

# a `<name>@<version>` and the `0x` name it names. The hub rules that a
# version never moves (trusted above), so once a name has named a hash the pair
# is a fact, and the lock records it under `[names]` beside the package it
# names, which is recorded under its hash like any hub package.
type Name is Data:
  Name{nv: String, hash: String}

# the `0x` name an import carries, which is everything before its first `/`
def spec.hash(spec: String) -> String:
  K.word(String.split(spec, '/'), 0n)

# an import's package, or nothing when it names a module of this project
def spec.put(+spec: String) -> List<&2, String>:
  Bool.pick(List<&2, String>, K.is_hub(spec), [spec.hash(spec)], [])

# every package a list of imports names
def specs(ms: List<&2, String>) -> List<&2, String>:
  match ms:
    case []:
      []
    case h <> t:
      List.append(&2, String, spec.put(h), specs(t))

# an import's `<name>@<version>`, or nothing when it names no package by
# name. A named import is a dependency, never a module of this project
# (laws/NamedImportIsHubDependency.bend), whether or not the hub rules its
# name in.
def named.put(+spec: String) -> List<&2, String>:
  +nv = K.named.of(spec)
  Bool.pick(List<&2, String>, String.is_empty(nv), [], [nv])

# every name a list of imports names
def named(ms: List<&2, String>) -> List<&2, String>:
  match ms:
    case []:
      []
    case h <> t:
      List.append(&2, String, named.put(h), named(t))

# every import the sources of one package make, as their headers write them.
# A header is read a character at a time and `ez lock` asks about every
# package more than once, so the hashes and the names an import list holds are
# both taken from one reading.
def imports(srcs: List<&2, String>) -> List<&2, String>:
  match srcs:
    case []:
      []
    case h <> t:
      List.append(&2, String, K.header(h), imports(t))

# every package the sources of one package import by hash
def kids(srcs: List<&2, String>) -> List<&2, String>:
  specs(imports(srcs))

# every name the sources of one package import
def kids.named(srcs: List<&2, String>) -> List<&2, String>:
  named(imports(srcs))

# the hash this name names when it is the one looked for, otherwise the
# rest's. The rest arrives as a thunk, so the first hit ends the scan.
def name.at(hit: Bool, hash: String, rest: Unit -> String) -> String:
  match hit:
    case True{}:
      hash
    case False{}:
      rest(Unit{})

# the hash a table of names gives a name, the first it records for it, or ""
# when it records none
def name.find(ns: List<&2, Name>, +nv: String) -> String:
  match ns:
    case []:
      ""
    case Name{+n, h} <> t:
      name.at(String.eq(n, nv), h, _u => name.find(t, nv))

# a name's hash, or nothing when the table does not resolve it
def name.put(+hash: String) -> List<&2, String>:
  Bool.pick(List<&2, String>, String.is_empty(hash), [], [hash])

# the hashes a table gives a list of names, leaving out the ones it does not
# resolve
def name.hashes(+ns: List<&2, Name>, nvs: List<&2, String>) -> List<&2, String>:
  match nvs:
    case []:
      []
    case +h <> t:
      List.append(&2, String, name.put(name.find(ns, h)), name.hashes(ns, t))

# the packages a list of imports names, by hash and by a name the table
# resolves
def kids.of(+ns: List<&2, Name>, +ms: List<&2, String>) -> List<&2, String>:
  List.append(&2, String, specs(ms), name.hashes(ns, named(ms)))

# every package the sources of one package import, by hash and by a name the
# table resolves
def kids.in(+ns: List<&2, Name>, srcs: List<&2, String>) -> List<&2, String>:
  kids.of(ns, imports(srcs))

# a name with the hash the table gives it, or nothing when it gives none
def name.one(+nv: String, +hash: String) -> List<&2, Name>:
  Bool.pick(List<&2, Name>, String.is_empty(hash), [], [Name{nv, hash}])

# each name the table resolves, with its hash; one it does not is left out
def name.pairs(+ns: List<&2, Name>, nvs: List<&2, String>) -> List<&2, Name>:
  match nvs:
    case []:
      []
    case +h <> t:
      List.append(&2, Name, name.one(h, name.find(ns, h)), name.pairs(ns, t))

# whether a hash is a package's `0x` name as bend reads one out of a names
# file: `0x` and 32 lowercase hex digits
def hex.char(+ch: Char) -> Bool:
  +x = Char.to_u32(ch)
  Bool.or(Char.is_digit(ch), Bool.and(U32.is_ge(x, 97), U32.is_le(x, 102)))

def hex.all(text: String) -> Bool:
  match text:
    case SNil{}:
      True{}
    case SCon{+h, t}:
      +rest = hex.all(t)
      Bool.and(hex.char(h), rest)

def hash.ok(+hash: String) -> Bool:
  Bool.and(Nat.is_eq(String.length(hash), 34n),
    Bool.and(String.starts_with(hash, "0x"), hex.all(String.drop(hash, 2n))))

# the text of the file bend reads a name's hash from, `$BEND_LIB/names/<nv>`
def name.text(+hash: String) -> String:
  hash ++ "\n"

# a name kept when the hub rules it in and it names a `0x` hash, since that
# is the only pair bend would read back
def name.valid(name: Name) -> Bool:
  Name{+nv, +hash} = name
  Bool.and(K.name.ok(nv), hash.ok(hash))

def names.valid.pick(ok: Bool, +name: Name, rest: List<&2, Name>) -> List<&2, Name>:
  match ok:
    case True{}:
      name <> rest
    case False{}:
      rest

# the names of a list that bend would read back
def names.valid(ns: List<&2, Name>) -> List<&2, Name>:
  match ns:
    case []:
      []
    case +h <> t:
      names.valid.pick(name.valid(h), h, names.valid(t))

# a table's path, as segments
def segs(sect: T.Sect) -> List<&2, String>:
  T.Sect{n, _ps} = sect
  T.segments(n)

# whether a table's path is these three segments
def is3(+ss: List<&2, String>, first: String, second: String, third: String) -> Bool:
  Bool.and(Nat.is_eq(List.length(&2, String, ss), 3n),
    Bool.and(String.eq(K.word(ss, 0n), first),
      Bool.and(String.eq(K.word(ss, 1n), second), String.eq(K.word(ss, 2n), third))))

# whether a table's path is one segment, this one
def named1(+ss: List<&2, String>, first: String) -> Bool:
  Bool.and(Nat.is_eq(List.length(&2, String, ss), 1n), String.eq(K.word(ss, 0n), first))

# whether a table's path is three segments, headed and tailed by these, whatever
# the hash between them is
def named3(+ss: List<&2, String>, first: String, third: String) -> Bool:
  Bool.and(Nat.is_eq(List.length(&2, String, ss), 3n),
    Bool.and(String.eq(K.word(ss, 0n), first), String.eq(K.word(ss, 2n), third)))

# the pairs of a table when it is the one asked for, otherwise the rest's
def at.pick(hit: Bool, sect: T.Sect, rest: List<&2, T.Kv>) -> List<&2, T.Kv>:
  match hit:
    case True{}:
      T.Sect{_n, ps} = sect
      ps
    case False{}:
      rest

# the pairs of the table at this three segment path, or none
def at3(ss: List<&2, T.Sect>, +first: String, +second: String, +third: String) -> List<&2, T.Kv>:
  match ss:
    case []:
      []
    case +h <> t:
      at.pick(is3(segs(h), first, second, third), h, at3(t, first, second, third))

# a member's origin keeps its directory and entry; anything else is the hub
def src.member(member: Bool, +ps: List<&2, T.Kv>) -> Src:
  match member:
    case True{}:
      Member{T.value(ps, "path"), T.value(ps, "entry")}
    case False{}:
      Hub{}

# a git origin keeps every key it was written with
def src.go(git: Bool, +member: Bool, +ps: List<&2, T.Kv>) -> Src:
  match git:
    case True{}:
      Git{T.value(ps, "url"), T.value(ps, "rev"), T.value(ps, "entry"),
        T.value(ps, "root"), T.value(ps, "narHash"), T.value(ps, "tag")}
    case False{}:
      src.member(member, ps)

# where a table says a package's bytes come from
def src_of(+ps: List<&2, T.Kv>) -> Src:
  +kind = T.value(ps, "kind")
  src.go(String.eq(kind, "git"), String.eq(kind, "member"), ps)

# a dependency that is not a git one as an origin: a workspace member's tree,
# which only the joint ledger names, or the hub
def ledger.other(src: M.Source, +entry: String) -> Src:
  match src:
    case M.Hub{_named}:
      Hub{}
    case M.Git{_url, _rev, _tag, _root, _nar, _vend}:
      Hub{}
    case M.Member{path, _named}:
      Member{path, entry}

# a ledger's dependency as an origin: the repo and rev it names, or the hub.
# A hub dependency is recorded too, so that a package the ledger names is told
# apart from one it does not, which also resolves from the hub but is not
# vouched for by anything a clone has.
def ledger.put(git: Bool, +dep: M.Dep) -> List<&2, Origin>:
  match git:
    case True{}:
      [Origin{M.dep.hash(dep), Git{M.source.url(M.source.dep(dep)),
        M.source.rev(M.source.dep(dep)), M.dep.entry(dep),
        M.source.root(M.source.dep(dep)), M.source.nar(M.source.dep(dep)),
        M.source.tag(M.source.dep(dep))}}]
    case False{}:
      [Origin{M.dep.hash(dep), ledger.other(M.source.dep(dep), M.dep.entry(dep))}]

# every origin a ledger's dependencies record, in the order written
def ledger.origins(ds: List<&2, M.Dep>) -> List<&2, Origin>:
  match ds:
    case []:
      []
    case +h <> t:
      List.append(&2, Origin,
        ledger.put(M.source.is_git(M.source.dep(h)), h), ledger.origins(t))

# every origin a ledger records. A ledger that would not parse records none,
# so a broken ez.toml leaves the lock exactly where it was without a guess.
def ledger.read(parsed: M.Read) -> List<&2, Origin>:
  match parsed:
    case M.Bad{_why}:
      []
    case M.Good{m}:
      M.Manifest{_n, _e, _b, _h, _pa, _pv, ds, _ts} = m
      ledger.origins(ds)

# a dependency's name, when the ledger records it by one
def ledger.name(+dep: M.Dep) -> List<&2, Name>:
  +nv = M.source.nv(M.source.dep(dep))
  Bool.pick(List<&2, Name>, String.is_empty(nv), [], [Name{nv, M.dep.hash(dep)}])

# every name a ledger's dependencies record, each with the hash it named when
# it was added
def ledger.names.of(ds: List<&2, M.Dep>) -> List<&2, Name>:
  match ds:
    case []:
      []
    case +h <> t:
      List.append(&2, Name, ledger.name(h), ledger.names.of(t))

# every name a ledger records. One that would not parse records none.
def ledger.names(parsed: M.Read) -> List<&2, Name>:
  match parsed:
    case M.Bad{_why}:
      []
    case M.Good{m}:
      M.Manifest{_n, _e, _b, _h, _pa, _pv, ds, _ts} = m
      ledger.names.of(ds)

# the hub name a tool is pinned by, or nothing for one pinned in a git repo
def tool.hub(tool: M.Cli) -> List<&2, String>:
  M.Cli{_n, _e, _b, src} = tool
  +nv = M.source.nv(src)
  Bool.pick(List<&2, String>, String.is_empty(nv), [], [nv])

# every hub name a list of tools is pinned by, in the order written
def tool.hubs(ts: List<&2, M.Cli>) -> List<&2, String>:
  match ts:
    case []:
      []
    case h <> t:
      List.append(&2, String, tool.hub(h), tool.hubs(t))

# every hub name a ledger's tools are pinned by. One that would not parse has
# none.
def ledger.tools(parsed: M.Read) -> List<&2, String>:
  tool.hubs(M.tools_of(parsed))

# this origin's source when the hash matches, otherwise whatever the rest gave
def origin.at(known: Origin, rest: Src, wanted: String) -> Src:
  Origin{n, s} = known
  Bool.pick(Src, String.eq(n, wanted), s, rest)

# where a package comes from, which is the hub unless an origin says otherwise
def origin(ds: List<&2, Origin>, +wanted: String) -> Src:
  match ds:
    case []:
      Hub{}
    case x <> t:
      origin.at(x, origin(t, wanted), wanted)

# the hash an origin is recorded under
def origin.hash(known: Origin) -> String:
  Origin{n, _s} = known
  n

# one `<sha256> <path>` line of a manifest
def line.put(+ws: List<&2, String>) -> List<&2, K.Item>:
  Bool.pick(List<&2, K.Item>, Nat.is_eq(List.length(&2, String, ws), 2n),
    [K.Item{K.word(ws, 1n), K.word(ws, 0n)}], [])

# every file a manifest names
def manifest.files(ls: List<&2, String>) -> List<&2, K.Item>:
  match ls:
    case []:
      []
    case h <> t:
      List.append(&2, K.Item, line.put(K.words(h)), manifest.files(t))

# a url under the hub
def url_of(+hub: String, +hash: String, at: String) -> String:
  hub ++ "/" ++ hash ++ "/" ++ at

# bend accepts any prefix of the sha256, and a package's `0x` name is the first
# 32 characters of its manifest's digest
def want(+hash: String) -> String:
  String.drop(hash, 2n)

# why a fetched checkout is not the one the ledger pins, or "" when it is.
# The NAR hash is over the whole checkout, so a rev that no longer holds what
# it held when it was pinned is caught here, before anything is laid out. A
# ledger with no NAR hash has nothing to check the checkout against, and an
# unchecked tree is not one a lock may record.
def nar.why.go(none: Bool, same: Bool, +want: String, +got: String, +url: String, +rev: String) -> String:
  match none:
    case True{}:
      "ez: no narHash is recorded for " ++ url ++ " at " ++ rev ++
        ", so its tree cannot be checked; run `ez lock --upgrade` to pin it"
    case False{}:
      match same:
        case True{}:
          ""
        case False{}:
          "ez: " ++ url ++ " at " ++ rev ++ " has narHash " ++ got ++
            ", and the one recorded is " ++ want

def nar.why(+want: String, +got: String, +url: String, +rev: String) -> String:
  nar.why.go(String.is_empty(want), String.eq(want, got), want, got, url, rev)

# the hash a package is recorded under
def pack.hash(package: Pack) -> String:
  Pack{h, _s, _f} = package
  h

# one step of a scan that is looking for one hit. Every scan in this file
# wants it, so it is stated once here.
#
# `Bool.or` is an ordinary function and reduces both of its sides, so a scan
# written with it reads the whole list even when the head answers. The rest of
# the scan arrives as a thunk, which is a value, and only the arm that wants
# it applies it; handed in as an ordinary argument it would be reduced before
# this def could decline it.
def any.step(here: Bool, rest: Unit -> Bool) -> Bool:
  match here:
    case True{}:
      True{}
    case False{}:
      rest(Unit{})

# whether the ledger names a package. One it does not name still resolves from
# the hub, since the hub serves bytes by the hash they digest to, but when the
# hub does not have it there is nothing else to ask: nothing a clone has says
# where it came from, so the lock says that and stops.
def known(ds: List<&2, Origin>, +wanted: String) -> Bool:
  match ds:
    case []:
      False{}
    case x <> t:
      any.step(String.eq(origin.hash(x), wanted), _u => known(t, wanted))

# whether a package is already resolved. The wanted hash is compared first,
# the way pkg's `fresh` compares a path, so a walk that passes over a hash it
# has is a walk whose hashes are distinct without a symmetry lemma.
def has(ds: List<&2, Pack>, +wanted: String) -> Bool:
  match ds:
    case []:
      False{}
    case x <> t:
      any.step(String.eq(wanted, pack.hash(x)), _u => has(t, wanted))

# whether a name is already among the ones a walk has seen. Base's
# `List.contains` applies an erased equality, which Bend's termination check
# cannot see through; this scan is structural. `any.step` is what lets it
# stop at the name it was looking for instead of reading past it.
def seen.holds(xs: List<&2, String>, +needle: String) -> Bool:
  match xs:
    case []:
      False{}
    case +h <> t:
      any.step(String.eq(h, needle), _u => seen.holds(t, needle))

# a key worth writing, or nothing at all when its value is empty, so an absent
# tag leaves no trace
def kv(key: String, +val: String) -> List<&2, T.Kv>:
  Bool.pick(List<&2, T.Kv>, String.is_empty(val), [], [T.Kv{key, val}])

# the keys a source contributes to the lock
def src.pairs(source: Src) -> List<&2, T.Kv>:
  match source:
    case Hub{}:
      [T.Kv{"kind", "hub"}]
    case Git{url, rev, entry, root, nar, tag}:
      List.concat(&2, T.Kv,
        [[T.Kv{"kind", "git"}], kv("url", url), kv("rev", rev), kv("entry", entry),
         kv("root", root), kv("narHash", nar), kv("tag", tag)])
    case Member{path, entry}:
      List.concat(&2, T.Kv, [[T.Kv{"kind", "member"}], kv("path", path), kv("entry", entry)])

# a file of a package as a `"<path>" = "<sha256>"` pair
def file.pair(item: K.Item) -> T.Kv:
  K.Item{at, sum} = item
  T.Kv{at, sum}

# every file of a package, in path order
def file.pairs(fs: List<&2, K.Item>) -> List<&2, T.Kv>:
  match fs:
    case []:
      []
    case h <> t:
      file.pair(h) <> file.pairs(t)

# the two tables a package is written as, from its files already in path
# order and each one once
def pack.sects.of(hash: String, src: Src, fs: List<&2, K.Item>) -> List<&2, T.Sect>:
  +at = "packages." ++ T.quote(hash)
  [T.Sect{at ++ ".source", src.pairs(src)},
   T.Sect{at ++ ".files", file.pairs(fs)}]

# the two tables a package is written as
def pack.sects(package: Pack) -> List<&2, T.Sect>:
  Pack{hash, src, files} = package
  pack.sects.of(hash, src, K.files_of(files))

# every package, in hash order
def pack.all(ps: List<&2, Pack>) -> List<&2, T.Sect>:
  match ps:
    case []:
      []
    case h <> t:
      List.append(&2, T.Sect, pack.sects(h), pack.all(t))

# packages are written in hash order, so a lock is the same text however it was
# resolved
def pack.le(left: Pack, right: Pack) -> Bool:
  String.is_le(pack.hash(left), pack.hash(right))

# where a package goes among the packages already in order. The rest of the
# insertion is a parameter, because two defs that call each other are not
# allowed.
def pack.ins.put(le: Bool, item: Pack, head: Pack, tail: List<&2, Pack>, rest: List<&2, Pack>) -> List<&2, Pack>:
  match le:
    case True{}:
      item <> (head <> tail)
    case False{}:
      head <> rest

# a package inserted into a list already in hash order
def pack.ins(ps: List<&2, Pack>, +item: Pack) -> List<&2, Pack>:
  match ps:
    case []:
      [item]
    case Con{+h, +t}:
      pack.ins.put(pack.le(item, h), item, h, t, pack.ins(t, item))

# the packages in hash order. Insertion rather than Base's `List.sort`: that
# one is a fuelled bottom-up merge sort, whose recursion Bend cannot check, so
# it is reported as unsafe and every proof downstream of it inherits the
# report. An insertion sort shrinks its list at every step, so Bend checks it,
# and a lock names tens of packages, not thousands.
def pack.sort(ps: List<&2, Pack>) -> List<&2, Pack>:
  match ps:
    case []:
      []
    case Con{+h, t}:
      pack.ins(pack.sort(t), h)

# the `[lock]` table: what resolved the lock. The bend that ran the lock is
# not recorded: it is not something a clone has, and the flake pins the bend
# a build uses. A lock written before this that records one still reads,
# since nothing reads the key.
def lock.sect(hub: String) -> T.Sect:
  T.Sect{"lock", [T.Kv{"version", "2"}, T.Kv{"hub", hub}]}

# the lock as a document: what resolved it, then every package it resolved,
# in hash order. `render` writes its text a block at a time; that the two
# agree is stated by no law.
def doc(hub: String, ps: List<&2, Pack>) -> List<&2, T.Sect>:
  List.append(&2, T.Sect, [lock.sect(hub)], pack.all(pack.sort(ps)))

# a package's two tables as one block of text, filed under its hash. The lock
# puts packages in hash order by sorting these blocks with `K.file.sort`,
# whose order-independence pkg proves; a second sort over packages would need
# that proof again, and Bend's function values are linear, so one sort by a
# key function applied at every comparison cannot be written. A block's path
# is its package's hash, so distinct hashes are distinct paths.
def pack.block(package: Pack) -> K.Item:
  Pack{+hash, src, files} = package
  K.Item{hash, T.render(pack.sects.of(hash, src, K.files_of(files)))}

# every package, as its block
def pack.blocks(ps: List<&2, Pack>) -> List<&2, K.Item>:
  match ps:
    case []:
      []
    case h <> t:
      pack.block(h) <> pack.blocks(t)

# the text of every block, in the order given
def block.texts(bs: List<&2, K.Item>) -> List<&2, String>:
  match bs:
    case []:
      []
    case K.Item{_hash, text} <> t:
      text <> block.texts(t)

# the lock's text: the `[lock]` table, each block in the order given, then
# the rest, assembled as ez's document text (`T.render`) and written as
# eztoml writes it (`T.normal`). Every part of it is fixed by the blocks'
# order, so the order the walk found packages in does not reach the file
# (laws/LockIgnoresWalkOrder.bend).
def text.of(hub: String, bs: List<&2, K.Item>, rest: List<&2, String>) -> String:
  T.normal(String.join(T.render.sect(lock.sect(hub)) <>
    List.append(&2, String, block.texts(bs), rest), "\n"))

# the lock as the text written to ez.lock.toml, its packages in hash order
def render(hub: String, ps: List<&2, Pack>) -> String:
  text.of(hub, K.file.sort(pack.blocks(ps)), [])

# the keys a pinned CLI contributes. The same names a `[tools.*]` section
# uses in ez.toml, and not the `[packages.*]` source table.
def tool.pairs(+entry: String, +binary: String, source: M.Source) -> List<&2, T.Kv>:
  match source:
    case M.Hub{+named}:
      List.concat(&2, T.Kv, [kv("hub", named), kv("entry", entry), kv("bin", binary)])
    case M.Git{url, rev, tag, root, nar, _vend}:
      List.concat(&2, T.Kv,
        [kv("git", url), kv("rev", rev), kv("tag", tag), kv("root", root),
         kv("narHash", nar), kv("entry", entry), kv("bin", binary)])
    case M.Member{_path, _named}:
      List.concat(&2, T.Kv, [kv("entry", entry), kv("bin", binary)])

# one `[tools.<name>]` table
def tool.sect(pin: M.Cli) -> T.Sect:
  M.Cli{n, e, b, s} = pin
  T.Sect{"tools." ++ n, tool.pairs(e, b, s)}

# every pinned CLI, in the order the ledger holds them
def tool.sects(ts: List<&2, M.Cli>) -> List<&2, T.Sect>:
  match ts:
    case []:
      []
    case h <> t:
      tool.sect(h) <> tool.sects(t)

# what a lock records of the ledger it was made from, beside the packages:
# every dependency and every CLI, each as the ledger pins it
type Pins is Data:
  Pins{deps: List<&2, M.Dep>, tools: List<&2, M.Cli>}

# the pins of a ledger that was read
def pins(led: M.Read) -> Pins:
  match led:
    case M.Bad{_why}:
      Pins{[], []}
    case M.Good{mm}:
      M.Manifest{_n, _e, _b, _h, _pa, _pv, ds, ts} = mm
      Pins{ds, ts}

# the keys a dependency's pin contributes: the ones its `[deps.*]` section
# has in ez.toml, but for `vendor`, which says what to commit and is no part
# of what the dependency resolved to
def dep.pairs(+hash: String, +entry: String, source: M.Source) -> List<&2, T.Kv>:
  match source:
    case M.Hub{+named}:
      List.concat(&2, T.Kv, [kv("hash", hash), kv("hub", named), kv("entry", entry)])
    case M.Git{url, rev, tag, root, nar, _vend}:
      List.concat(&2, T.Kv,
        [kv("hash", hash), kv("git", url), kv("rev", rev), kv("tag", tag), kv("root", root),
         kv("narHash", nar), kv("entry", entry)])
    case M.Member{_path, _named}:
      []

# one `[deps.<name>]` table, for a dependency that is no workspace member: a
# member's package is the committed tree, which nothing resolves
def dep.sect(dep: M.Dep, rest: List<&2, T.Sect>) -> List<&2, T.Sect>:
  M.Dep{name, hash, entry, src} = dep
  match src:
    case M.Hub{named}:
      T.Sect{"deps." ++ name, dep.pairs(hash, entry, M.Hub{named})} <> rest
    case M.Git{url, rev, tag, root, nar, vend}:
      T.Sect{"deps." ++ name, dep.pairs(hash, entry, M.Git{url, rev, tag, root, nar, vend})} <> rest
    case M.Member{_path, _named}:
      rest

# every dependency's, in the order the ledger holds them
def dep.sects(ds: List<&2, M.Dep>) -> List<&2, T.Sect>:
  match ds:
    case []:
      []
    case hd <> tl:
      rest = dep.sects(tl)
      dep.sect(hd, rest)

# every table of the pins: the dependencies', then the tools'
def pin.sects(pn: Pins) -> List<&2, T.Sect>:
  Pins{ds, ts} = pn
  List.append(&2, T.Sect, dep.sects(ds), tool.sects(ts))

# the lock with its tools after the packages. An empty tool list adds no
# table, so a ledger with no tools writes the lock `render` writes.
def render.tools(ts: List<&2, M.Cli>, hub: String, ps: List<&2, Pack>) -> String:
  text.of(hub, K.file.sort(pack.blocks(ps)), T.render.all(tool.sects(ts)))

# a name as the pair the `[names]` table writes it as, which is the shape a
# file of a package is written in: its `<name>@<version>` as a quoted key and
# its hash as the value
def name.file(name: Name) -> K.Item:
  Name{nv, hash} = name
  K.Item{nv, hash}

# every name, so
def name.files(ns: List<&2, Name>) -> List<&2, K.Item>:
  match ns:
    case []:
      []
    case h <> t:
      name.file(h) <> name.files(t)

# the `[names]` table: every name the lock resolved, in name order and each
# once, sorted and deduplicated the way a package's files are. A lock that
# resolved no name has no such table, so a project with no named import
# locks to the text it always did.
def names.sects(ns: List<&2, Name>) -> List<&2, T.Sect>:
  match ns:
    case []:
      []
    case +h <> +t:
      [T.Sect{"names", file.pairs(K.files.kept(name.files(h <> t)))}]

# the packages a hub tool is built from: its own and every one that reaches,
# under the name it is pinned by. A build of the tool needs these alone, so
# it is the same build in every project that pins the tool, whatever else the
# project's lock holds.
type Closure is Data:
  Closure{nv: String, hashes: List<&2, String>}

# hashes as files are kept, to sort them as a package's files are
def hash.items(hs: List<&2, String>) -> List<&2, K.Item>:
  match hs:
    case []:
      []
    case h <> t:
      K.Item{h, ""} <> hash.items(t)

# the paths of files
def item.paths(fs: List<&2, K.Item>) -> List<&2, String>:
  match fs:
    case []:
      []
    case K.Item{h, _s} <> t:
      h <> item.paths(t)

# hashes in order, each once
def hash.sort(hs: List<&2, String>) -> List<&2, String>:
  item.paths(K.files_of(hash.items(hs)))

# a closure as the pair the `[closures]` table writes it as: its name, and
# its hashes in order with a space between them
def closure.file(closure: Closure) -> K.Item:
  Closure{nv, hs} = closure
  K.Item{nv, String.join(hash.sort(hs), " ")}

def closure.files(cs: List<&2, Closure>) -> List<&2, K.Item>:
  match cs:
    case []:
      []
    case h <> t:
      closure.file(h) <> closure.files(t)

# the `[closures]` table: every hub tool's packages, in name order. A lock
# with no hub tool has no such table.
def closures.sects(cs: List<&2, Closure>) -> List<&2, T.Sect>:
  match cs:
    case []:
      []
    case +h <> +t:
      [T.Sect{"closures", file.pairs(K.files_of(closure.files(h <> t)))}]

# the lock with its names, its hub tools' closures and then its pins after
# the packages
def render.names(ns: List<&2, Name>, cs: List<&2, Closure>, pn: Pins, hub: String, ps: List<&2, Pack>) -> String:
  text.of(hub, K.file.sort(pack.blocks(ps)),
    T.render.all(List.append(&2, T.Sect, names.sects(ns),
      List.append(&2, T.Sect, closures.sects(cs), pin.sects(pn)))))

# the same, told whether the tool list is empty
def render.pick(empty: Bool, hub: String, ps: List<&2, Pack>, ts: List<&2, M.Cli>) -> String:
  match empty:
    case True{}:
      render(hub, ps)
    case False{}:
      render.tools(ts, hub, ps)

# the `[lock]` table of a lock that was read
def lock.pairs(ss: List<&2, T.Sect>) -> List<&2, T.Kv>:
  match ss:
    case []:
      []
    case +h <> t:
      at.pick(named1(segs(h), "lock"), h, lock.pairs(t))

# the hub a lock was resolved against
def lock.hub(ss: List<&2, T.Sect>) -> String:
  T.value(lock.pairs(ss), "hub")

# the `[names]` table of a lock that was read
def names.pairs(ss: List<&2, T.Sect>) -> List<&2, T.Kv>:
  match ss:
    case []:
      []
    case +h <> t:
      at.pick(named1(segs(h), "names"), h, names.pairs(t))

# a pair of the `[names]` table as a name
def pair.name(kv: T.Kv) -> Name:
  T.Kv{k, v} = kv
  Name{k, v}

# every pair of the `[names]` table, as names
def pair.names(ps: List<&2, T.Kv>) -> List<&2, Name>:
  match ps:
    case []:
      []
    case h <> t:
      pair.name(h) <> pair.names(t)

# every name a lock records, in the order its table holds them
def names(+ss: List<&2, T.Sect>) -> List<&2, Name>:
  pair.names(names.pairs(ss))

# every name a lock's text records that bend would read back. A lock that
# does not parse records none.
def names.read(text: String) -> List<&2, Name>:
  names.valid(names(T.sects(T.parse(text))))

# the `[closures]` table of a lock that was read
def closures.pairs(ss: List<&2, T.Sect>) -> List<&2, T.Kv>:
  match ss:
    case []:
      []
    case +h <> t:
      at.pick(named1(segs(h), "closures"), h, closures.pairs(t))

# the packages a lock records for a hub tool's name, none when it records no
# closure under it
def closure.of(+ss: List<&2, T.Sect>, +nv: String) -> List<&2, String>:
  +text = T.value(closures.pairs(ss), nv)
  Bool.pick(List<&2, String>, String.is_empty(text), [], String.split(text, ' '))

# every hash a lock records, one per `[packages."<hash>".files]` table
def hash.put(hit: Bool, sect: T.Sect, rest: List<&2, String>) -> List<&2, String>:
  match hit:
    case True{}:
      T.Sect{n, _ps} = sect
      K.word(T.segments(n), 1n) <> rest
    case False{}:
      rest

# every hash a lock records
def hashes(ss: List<&2, T.Sect>) -> List<&2, String>:
  match ss:
    case []:
      []
    case +h <> t:
      hash.put(named3(segs(h), "packages", "files"), h, hashes(t))

# a pair of a files table as a file
def pair.file(kv: T.Kv) -> K.Item:
  T.Kv{k, v} = kv
  K.Item{k, v}

# every pair of a files table, as files
def pair.files(ps: List<&2, T.Kv>) -> List<&2, K.Item>:
  match ps:
    case []:
      []
    case h <> t:
      pair.file(h) <> pair.files(t)

# the package a lock records under this hash
def pack_of(+ss: List<&2, T.Sect>, +key: String) -> Pack:
  Pack{key, src_of(at3(ss, "packages", key, "source")),
    pair.files(at3(ss, "packages", key, "files"))}

# every package a lock records
def packs.at(+ss: List<&2, T.Sect>, hs: List<&2, String>) -> List<&2, Pack>:
  match hs:
    case []:
      []
    case h <> t:
      pack_of(ss, h) <> packs.at(ss, t)

# every package a lock records
def packs(+ss: List<&2, T.Sect>) -> List<&2, Pack>:
  packs.at(ss, hashes(ss))

# a package's source
def pack.src(package: Pack) -> Src:
  Pack{_h, s, _f} = package
  s

# whether a package comes from the hub
def src.served(source: Src) -> Bool:
  match source:
    case Hub{}:
      True{}
    case Git{_u, _r, _e, _ro, _n, _t}:
      False{}
    case Member{_p, _e}:
      False{}

# whether a lock records this hash as a package of this hub. A hash it does
# not record is looked for first: an absent source table would read as the
# hub's.
def records.hub(+ss: List<&2, T.Sect>, +hub: String, +key: String) -> Bool:
  Bool.and(String.eq(lock.hub(ss), hub),
    Bool.and(seen.holds(hashes(ss), key), src.served(pack.src(pack_of(ss, key)))))

# a package's files
def pack.files(package: Pack) -> List<&2, K.Item>:
  Pack{_h, _s, f} = package
  f

# the manifest text a package is served with
def pack.manifest(package: Pack) -> String:
  K.manifest_of(pack.files(package))

# where a package comes from, in a word
def src.kind(source: Src) -> String:
  match source:
    case Hub{}:
      "hub"
    case Git{_u, _r, _e, _ro, _n, _t}:
      "git"
    case Member{_p, _e}:
      "member"

# the commit a package is pinned to, or "" when it comes from the hub
def src.rev(source: Src) -> String:
  match source:
    case Hub{}:
      ""
    case Git{_u, rev, _e, _ro, _n, _t}:
      rev
    case Member{_p, _e}:
      ""

# the repo a package was vendored from, or "" when it comes from the hub
def src.url(source: Src) -> String:
  match source:
    case Hub{}:
      ""
    case Git{url, _r, _e, _ro, _n, _t}:
      url
    case Member{_p, _e}:
      ""

# the directory inside a checkout a vendored package's paths are written from
def src.root(source: Src) -> String:
  match source:
    case Hub{}:
      ""
    case Git{_u, _r, _e, root, _n, _t}:
      root
    case Member{_p, _e}:
      ""

# the NAR hash nix rebuilds a vendored package's checkout by, or "" when it
# comes from the hub
def src.nar(source: Src) -> String:
  match source:
    case Hub{}:
      ""
    case Git{_u, _r, _e, _ro, nar, _t}:
      nar
    case Member{_p, _e}:
      ""
