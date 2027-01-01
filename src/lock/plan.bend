# lock/plan: `ez lock` as a pure planner. It reads a World (lock/world.bend)
# and returns either the questions it still needs answered (`step`) or a Plan:
# the effects to run and how the command ends (`plan`). The interpreter
# (lock/run.bend) loops on `step`, answering each question by IO, until
# nothing is left to ask, then executes the plan.
#
# Under `--upgrade` the upgrade's questions come first (lock/up.bend): what
# the remote says each selected pin moves to. Once they are answered, the
# lock is planned exactly as a plain lock is, over the ledger the upgrade
# leaves rather than ez.toml as it was, and the upgrade's writes go around it
# in one plan: trees laid, ez.toml written once, `.gitignore`, the rewritten
# sources, the committed trees that moved removed, and the lock last.
#
# `wants` only scans the answers it has for imports; `plan` checks every
# package once, so a lock pays for each file's SHA-256 once however deep the
# import graph is. A package that fails a check may make `wants` ask for more
# than the lock needs, which costs a fetch and changes nothing, since `plan`
# refuses it.
#
# A named import, `import <name>@<version>/...`, is a hub package too
# (laws/NamedImportIsHubDependency.bend). One the project's own sources
# import must be a dependency ez.toml records by that name, and resolves to
# the hash that dependency is pinned to; one a package imports resolves the
# same way when ez.toml names it, then by the lock being rewritten, and only
# then by asking the hub, once (laws/ResolvedNotAsked.bend). The package it
# resolves to is walked and checked like any hub package, and the lock
# records every name it resolved under `[names]`.
#
# What a lock decides depends on a World only through `W.inputs`: the ledger
# it is made from, the upgrade's refusal if any, the committed sources, and
# the verdict on every answer. How a tree arrived only decides whether it is
# laid under BEND_LIB for the build that follows, which is a cache and not
# something the lock records.
import Base
import ./world.bend as W
import ../ledger/upgrade.bend as Led
import ./up.bend as Up
import ./lock.bend as L
import ../ledger/manifest.bend as M
import ../pkg/pkg.bend as K
import ../pkg/path.bend as Path
import ../share/pin.bend as Pin
import ../ez/named.bend as Named

# ---------------------------------------------------------------------------
# the walk

# a verdict looked up, or none when nothing has been asked about the hash yet
type Look is Data:
  Found{verdict: W.Verdict}
  Absent{}

# this verdict when it is the hash asked for, otherwise the rest's
def look.at(hit: Bool, verdict: W.Verdict, rest: Look) -> Look:
  match hit:
    case True{}:
      Found{verdict}
    case False{}:
      rest

# the first verdict recorded for a hash
def look(js: List<&2, W.Judged>, +hash: String) -> Look:
  match js:
    case []:
      Absent{}
    case W.Judged{+h, v} <> t:
      look.at(String.eq(h, hash), v, look(t, hash))

# a walk in progress: the hashes still queued, the packages resolved, the
# hashes still to be asked about, and the first refusal, "" while there is
# none. The walk is one step, which does not recurse, iterated; so a fact
# about the walk is a fact about one step, carried by induction on the fuel.
type Walk is Data:
  Walk{queue: List<&2, String>, packs: List<&2, L.Pack>, asks: List<&2, String>, bad: String}

# the first refusal wins
def first(+bad: String, why: String) -> String:
  Bool.pick(String, String.is_empty(bad), why, bad)

# a refusal's words, by the hash or the name refused: one refused with no
# words is still refused, or the lock would be written without it
def refused.why(+what: String, +why: String) -> String:
  Bool.pick(String, String.is_empty(why), "ez: " ++ what ++ " could not be read", why)

# one package, by its verdict. Its imports are queued by hash, and by the
# hash the table of names gives each name it imports.
def step.verdict(
  verdict: W.Verdict,
  +ns: List<&2, L.Name>,
  +src: L.Src,
  +hash: String,
  rest: List<&2, String>,
  packs: List<&2, L.Pack>,
  asks: List<&2, String>,
  bad: String
) -> Walk:
  match verdict:
    case W.No{why}:
      Walk{rest, packs, asks, first(bad, refused.why(hash, why))}
    case W.Ok{fs, ss}:
      Walk{List.append(&2, String, rest, L.kids.in(ns, ss)), L.Pack{hash, src, fs} <> packs,
        asks, bad}
    case W.Named{_names}:
      Walk{rest, packs, asks, first(bad, "ez: " ++ hash ++ " is imported as a package, and it is not one")}

# one package, asked about when nothing has answered for it yet
def step.look(
  found: Look,
  +ns: List<&2, L.Name>,
  +src: L.Src,
  +hash: String,
  rest: List<&2, String>,
  packs: List<&2, L.Pack>,
  asks: List<&2, String>,
  bad: String
) -> Walk:
  match found:
    case Absent{}:
      Walk{rest, packs, hash <> asks, bad}
    case Found{v}:
      step.verdict(v, ns, src, hash, rest, packs, asks, bad)

# a hash already resolved, or already asked about, is passed over. `wk` is
# the walk with the hash popped off its queue.
def step.pick(
  seen: Bool,
  +orgs: List<&2, L.Origin>,
  +ns: List<&2, L.Name>,
  +js: List<&2, W.Judged>,
  +hash: String,
  wk: Walk
) -> Walk:
  match seen:
    case True{}:
      wk
    case False{}:
      Walk{rest, packs, asks, bad} = wk
      step.look(look(js, hash), ns, L.origin(orgs, hash), hash, rest, packs, asks, bad)

# the next hash of the queue, or the walk as it is when the queue is empty
def step.pop(
  +orgs: List<&2, L.Origin>,
  +ns: List<&2, L.Name>,
  +js: List<&2, W.Judged>,
  queue: List<&2, String>,
  +packs: List<&2, L.Pack>,
  +asks: List<&2, String>,
  bad: String
) -> Walk:
  match queue:
    case []:
      Walk{[], packs, asks, bad}
    case +h <> t:
      step.pick(Bool.or(L.has(packs, h), L.seen.holds(asks, h)), orgs, ns, js, h,
        Walk{t, packs, asks, bad})

# one step of the walk
def walk.step(+orgs: List<&2, L.Origin>, +ns: List<&2, L.Name>, +js: List<&2, W.Judged>, wk: Walk) -> Walk:
  Walk{queue, packs, asks, bad} = wk
  step.pop(orgs, ns, js, queue, packs, asks, bad)

# whether a walk has nothing left in its queue
def walk.done(+wk: Walk) -> Bool:
  Walk{queue, _packs, _asks, _bad} = wk
  List.is_empty(&2, String, queue)

# a walk that ran out of fuel with its queue not empty, refused
def walk.spent(wk: Walk) -> Walk:
  Walk{queue, packs, asks, bad} = wk
  Walk{queue, packs, asks, first(bad, "ez: the import graph is too deep to lock")}

# the walk as it is when it is done, or one step further when it is not. The
# rest of the walk arrives as a function, since a def may not call itself from
# another def.
def walk.more(done: Bool, wk: Walk, go: Walk -> Walk) -> Walk:
  match done:
    case True{}:
      wk
    case False{}:
      go(wk)

# the fuel ran out: refused, unless the walk had just finished
def walk.out(done: Bool, wk: Walk) -> Walk:
  match done:
    case True{}:
      wk
    case False{}:
      walk.spent(wk)

# every package the queue reaches, each one once. A walk that runs out of fuel
# with the queue not empty is a refusal, never a lock of what it had so far.
def walk(fuel: Nat, +orgs: List<&2, L.Origin>, +ns: List<&2, L.Name>, +js: List<&2, W.Judged>, +wk: Walk) -> Walk:
  match fuel:
    case 0n:
      walk.out(walk.done(wk), wk)
    case 1n+f:
      walk.more(walk.done(wk), wk, now => walk(f, orgs, ns, js, walk.step(orgs, ns, js, now)))

# the packages a walk has resolved
def walk.packs(wk: Walk) -> List<&2, L.Pack>:
  Walk{_queue, packs, _asks, _bad} = wk
  packs

# every hub package one committed source imports. The committed trees under
# `.ez/` are packages, not the project's own sources.
def roots.one(+src: W.Source) -> List<&2, String>:
  W.Source{at, text} = src
  Bool.pick(List<&2, String>, String.starts_with(at, ".ez/"), [],
    L.specs(K.header(text)))

# every hub package the committed sources import. Every committed `.bend`
# file is a root, so no local import has to be followed, and a file that is
# not committed is never read.
def roots(fs: List<&2, W.Source>) -> List<&2, String>:
  match fs:
    case []:
      []
    case +h <> t:
      List.append(&2, String, roots.one(h), roots(t))

# every name one committed source imports, outside `.ez/`
def roots.named.one(+src: W.Source) -> List<&2, String>:
  W.Source{at, text} = src
  Bool.pick(List<&2, String>, String.starts_with(at, ".ez/"), [],
    L.named(K.header(text)))

# every name the committed sources import. Each must be one ez.toml records
# a dependency by.
def roots.named(fs: List<&2, W.Source>) -> List<&2, String>:
  match fs:
    case []:
      []
    case +h <> t:
      List.append(&2, String, roots.named.one(h), roots.named(t))

# whether a header's imports name no package, by hash or by name
def unpacked(+ms: List<&2, String>) -> Bool:
  Bool.and(List.is_empty(&2, String, L.specs(ms)), List.is_empty(&2, String, L.named(ms)))

# whether a committed source gives the walk no root and no name: it stands
# under `.ez/`, or it imports no package
def rootless(+src: W.Source) -> Bool:
  W.Source{at, text} = src
  Bool.or(String.starts_with(at, ".ez/"), unpacked(K.header(text)))

def sift.put(gone: Bool, src: W.Source, rest: List<&2, W.Source>) -> List<&2, W.Source>:
  match gone:
    case True{}:
      rest
    case False{}:
      src <> rest

# the committed sources that import a package, which are all a plain lock
# reads its roots and names from (laws/PlainLockReadsImporters.bend)
def sift(fs: List<&2, W.Source>) -> List<&2, W.Source>:
  match fs:
    case []:
      []
    case +h <> t:
      sift.put(rootless(h), h, sift(t))

def listing.sift(listing: W.Listing) -> W.Listing:
  match listing:
    case W.Unlisted{why}:
      W.Unlisted{why}
    case W.Listed{fs}:
      W.Listed{sift(fs)}

# a World with only the committed sources that import a package
def world.sift(world: W.World) -> W.World:
  W.World{args, ledger, listing, replies, ups} = world
  W.World{args, ledger, listing.sift(listing), replies, ups}

# the table of names a lock resolves names by: those ez.toml records, each
# with the hash it is pinned to, first, then those the answers resolve, the lock
# being rewritten's before the hub's
def table(+led: M.Read, js: List<&2, W.Judged>) -> List<&2, L.Name>:
  List.append(&2, L.Name, L.ledger.names(led), W.names.of(js))

# how many hashes a list of imports can queue: one for each package it names,
# by hash or by name
def fuel.imports(+ms: List<&2, String>) -> Nat:
  Nat.add(List.length(&2, String, L.specs(ms)), List.length(&2, String, L.named(ms)))

# how many hashes one verdict can queue: those its texts import
def fuel.verdict(verdict: W.Verdict) -> Nat:
  match verdict:
    case W.Ok{_fs, ss}:
      fuel.imports(L.imports(ss))
    case W.No{_why}:
      0n
    case W.Named{_names}:
      0n

# how many hashes every verdict can queue between them
def fuel.judged(js: List<&2, W.Judged>) -> Nat:
  match js:
    case []:
      0n
    case W.Judged{_h, v} <> t:
      Nat.add(fuel.verdict(v), fuel.judged(t))

# how many steps the walk may take: one for each hash the queue starts with,
# one for each hash a verdict can queue, since a hash is resolved at most
# once, and one more to spare. That is a step for every hash the walk can
# queue, and it is a function of the walk's inputs rather than a fixed
# number, as the add walk's is: a proof about inputs it does not know leaves it unevaluated,
# where bend 2.0.33 and 2.0.34 compare a fixed fuel's walk one stack frame a
# step and overflow the checker past about 10000.
def walk.fuel(queue: List<&2, String>, js: List<&2, W.Judged>) -> Nat:
  Nat.add(1n, Nat.add(List.length(&2, String, queue), fuel.judged(js)))

# the hashes a walk starts from: every package the committed sources import
# by hash, every one they import by a name the table resolves, and the
# package of every hub tool the ledger pins
# what the committed sources of a listing name: their imports by hash and by
# name. A round walks them and asks about them over and over, so they are read
# once and handed on.
type Fronts is Data:
  Fronts{roots: List<&2, String>, named: List<&2, String>}

def fronts.named(fr: Fronts) -> List<&2, String>:
  Fronts{_roots, named} = fr
  named

def queue.with(+fr: Fronts, +led: M.Read, +ns: List<&2, L.Name>) -> List<&2, String>:
  Fronts{roots, named} = fr
  List.append(&2, String, roots, L.name.hashes(ns, List.append(&2, String, named, L.ledger.tools(led))))

# the hashes a walk starts from, over the sources themselves
def queue(+led: M.Read, +fs: List<&2, W.Source>, +ns: List<&2, L.Name>) -> List<&2, String>:
  queue.with(Fronts{roots(fs), roots.named(fs)}, led, ns)

# the committed sources a listing holds, none when git could not list them
def listing.files(listing: W.Listing) -> List<&2, W.Source>:
  match listing:
    case W.Unlisted{_why}:
      []
    case W.Listed{fs}:
      fs

# what a listing names, none when git could not list it
def fronts(+listing: W.Listing) -> Fronts:
  Fronts{roots(listing.files(listing)), roots.named(listing.files(listing))}

# the names handed on, or else the listing's, read now
def fronts.or(held: Maybe<&2, Fronts>, +listing: W.Listing) -> Fronts:
  match held:
    case None{}:
      fronts(listing)
    case Some{fr}:
      fr

# the walk from every committed source and every hub tool. A listing git
# could not give is a walk refused before its first step.
def walk.of.with(+fr: Fronts, +led: M.Read, listing: W.Listing, +ns: List<&2, L.Name>, +js: List<&2, W.Judged>) -> Walk:
  match listing:
    case W.Unlisted{why}:
      Walk{[], [], [], why}
    case W.Listed{_fs}:
      +qu = queue.with(fr, led, ns)
      walk(walk.fuel(qu, js), L.ledger.read(led), ns, js, Walk{qu, [], [], ""})

def walk.of(+led: M.Read, +listing: W.Listing, +ns: List<&2, L.Name>, +js: List<&2, W.Judged>) -> Walk:
  walk.of.with(fronts(listing), led, listing, ns, js)

# the texts of a package the walk resolved, as its verdict holds them
def pack.srcs(found: Look) -> List<&2, String>:
  match found:
    case Absent{}:
      []
    case Found{v}:
      match v:
        case W.Ok{_fs, ss}:
          ss
        case _:
          []

# every name the packages a walk resolved import
def packs.named(+js: List<&2, W.Judged>, ps: List<&2, L.Pack>) -> List<&2, String>:
  match ps:
    case []:
      []
    case +h <> t:
      List.append(&2, String, L.kids.named(pack.srcs(look(js, L.pack.hash(h)))),
        packs.named(js, t))

# every name a lock needs that no committed source imports: the ones its
# hub tools are pinned by, and the ones the packages it walked import
def named.far(+led: M.Read, +js: List<&2, W.Judged>, packs: List<&2, L.Pack>) -> List<&2, String>:
  List.append(&2, String, L.ledger.tools(led), packs.named(js, packs))

# the hashes of packages
def packs.hashes(ps: List<&2, L.Pack>) -> List<&2, String>:
  match ps:
    case []:
      []
    case h <> t:
      L.pack.hash(h) <> packs.hashes(t)

# a hub tool's name, and the walk from its package alone
type Reach is Data:
  Reach{nv: String, wk: Walk}

# the walk from one package: every package a build of it needs
def reach.of(+ns: List<&2, L.Name>, +js: List<&2, W.Judged>, +hash: String) -> Walk:
  walk(walk.fuel([hash], js), [], ns, js, Walk{[hash], [], [], ""})

# every hub tool, so
def reaches(+ns: List<&2, L.Name>, +js: List<&2, W.Judged>, nvs: List<&2, String>) -> List<&2, Reach>:
  match nvs:
    case []:
      []
    case +h <> t:
      Reach{h, reach.of(ns, js, L.name.find(ns, h))} <> reaches(ns, js, t)

# what stops a lock when a walk did not end with every package read, or ""
def walk.why(+wk: Walk) -> String:
  Walk{_queue, _packs, asks, +bad} = wk
  match asks:
    case []:
      bad
    case +h <> _t:
      Bool.pick(String, String.is_empty(bad), "ez: " ++ h ++ " was never read, so there is nothing to lock it from",
        bad)

# the first of these walks that stops the lock, or ""
def reaches.why(rs: List<&2, Reach>) -> String:
  match rs:
    case []:
      ""
    case Reach{_nv, wk} <> t:
      +rest = reaches.why(t)
      +why = walk.why(wk)
      Bool.pick(String, String.is_empty(why), rest, why)

# each hub tool's closure: the hashes its walk reached
def closures(rs: List<&2, Reach>) -> List<&2, L.Closure>:
  match rs:
    case []:
      []
    case Reach{nv, wk} <> t:
      L.Closure{nv, packs.hashes(walk.packs(wk))} <> closures(t)

# why a plain lock cannot copy the ledger's tool pins, or "" when it can. A
# ledger that does not parse is refused here too.
def need.why(ledger: M.Read) -> String:
  match ledger:
    case M.Bad{why}:
      M.said(why)
    case M.Good{m}:
      M.Manifest{_n, _e, _b, _h, _pa, _pv, _ds, ts} = m
      Pin.gaps(ts)

# ---------------------------------------------------------------------------
# what the lock may hold

# whether a key or value can be written as it is, by the ledger's own rule
def clean(text: String) -> Bool:
  M.clean(text)

# whether every string in a list can be written as it is
def clean.all(ss: List<&2, String>) -> Bool:
  match ss:
    case []:
      True{}
    case h <> t:
      +rest = clean.all(t)
      Bool.and(clean(h), rest)

# every value a package's source writes
def src.values(source: L.Src) -> List<&2, String>:
  match source:
    case L.Hub{}:
      []
    case L.Git{url, rev, entry, root, nar, tag}:
      [url, rev, entry, root, nar, tag]
    case L.Member{path, entry}:
      [path, entry]

# every path and sum a package's files write
def file.values(fs: List<&2, K.Item>) -> List<&2, String>:
  match fs:
    case []:
      []
    case K.Item{at, sum} <> t:
      at <> (sum <> file.values(t))

# every hash, key and value a package writes
def pack.values(pack: L.Pack) -> List<&2, String>:
  L.Pack{hash, src, fs} = pack
  hash <> List.append(&2, String, src.values(src), file.values(fs))

# whether a file path holds no `=`. A path is written as a quoted key, and
# `bootstrap.sh`, which reads the lock without ez, cuts a pair line at its
# first `=`, so a path holding one would read back there as another path with
# another sum. eztoml 0.4 reads a quoted key whole; the restriction lifts when
# bootstrap.sh does too.
def path.eqless(text: String) -> Bool:
  match text:
    case SNil{}:
      True{}
    case SCon{+h, t}:
      +rest = path.eqless(t)
      Bool.and(Bool.not(Char.is_eq(h, '=')), rest)

# whether no file path of a package holds `=`
def paths.ok(fs: List<&2, K.Item>) -> Bool:
  match fs:
    case []:
      True{}
    case K.Item{at, _sum} <> t:
      +rest = paths.ok(t)
      Bool.and(path.eqless(at), rest)

# whether every package can be written, and no hash is written twice
def packs.ok(ps: List<&2, L.Pack>) -> Bool:
  match ps:
    case []:
      True{}
    case +h <> +t:
      +rest = packs.ok(t)
      Bool.and(Bool.and(paths.ok(L.pack.files(h)),
        Bool.and(clean.all(pack.values(h)), Bool.not(L.has(t, L.pack.hash(h))))),
        rest)

# every name, key and value a tool pin writes
def tool.values(pin: M.Cli) -> List<&2, String>:
  M.Cli{n, e, b, s} = pin
  match s:
    case M.Hub{named}:
      [n, e, b, named]
    case M.Git{url, rev, tag, root, nar, _vend}:
      [n, e, b, url, rev, tag, root, nar]
    case M.Member{_path, _named}:
      [n, e, b]

# whether every tool pin can be written
def tools.ok(ts: List<&2, M.Cli>) -> Bool:
  match ts:
    case []:
      True{}
    case h <> t:
      +rest = tools.ok(t)
      Bool.and(clean.all(tool.values(h)), rest)

# every name and value a dependency's pin writes
def dep.values(dep: M.Dep) -> List<&2, String>:
  M.Dep{n, h, e, s} = dep
  match s:
    case M.Hub{named}:
      [n, h, e, named]
    case M.Git{url, rev, tag, root, nar, _vend}:
      [n, h, e, url, rev, tag, root, nar]
    case M.Member{_path, _named}:
      []

# whether every dependency's pin can be written
def deps.ok(ds: List<&2, M.Dep>) -> Bool:
  match ds:
    case []:
      True{}
    case h <> t:
      +rest = deps.ok(t)
      Bool.and(clean.all(dep.values(h)), rest)

# whether every pin can be written
def pins.ok(pn: L.Pins) -> Bool:
  L.Pins{ds, ts} = pn
  Bool.and(deps.ok(ds), tools.ok(ts))

# whether a lock can be written so that it reads back: every hash is written
# once, no hash, key or value holds `"`, `\` or a control character but a tab, and no file path
# holds `=` (eztoml#24, above). The planner
# refuses a lock that is not, so every lock ez writes is one of these.
def lockable(ps: List<&2, L.Pack>, pn: L.Pins, hub: String) -> Bool:
  Bool.and(clean(hub), Bool.and(packs.ok(ps), pins.ok(pn)))

# the first path among a package's files that holds `=`, or "" when none
# does. A path that holds one is not empty, so "" is never such a path.
def path.eq.pick(ok: Bool, at: String, rest: String) -> String:
  match ok:
    case True{}:
      rest
    case False{}:
      at

def path.eq.first(fs: List<&2, K.Item>) -> String:
  match fs:
    case []:
      ""
    case K.Item{+at, _sum} <> t:
      path.eq.pick(path.eqless(at), at, path.eq.first(t))

# why a package with such a path cannot be locked, naming it and the path
def path.eq.why(+hash: String, +at: String) -> String:
  "ez: ez.lock.toml cannot be written: package " ++ hash ++ " has a file " ++
    at ++ " whose path holds `=`, which the lock's TOML reader would cut the" ++
    " key at (https://github.com/Emerging-Patterns/eztoml/issues/24)"

# the reason for the first package with such a path, or the rest's
def packs.eq.pick(none: Bool, +hash: String, +at: String, rest: String) -> String:
  match none:
    case True{}:
      rest
    case False{}:
      path.eq.why(hash, at)

# why the first package with a path holding `=` cannot be locked, or "" when
# no package has one
def packs.eq(ps: List<&2, L.Pack>) -> String:
  match ps:
    case []:
      ""
    case L.Pack{+hash, _src, fs} <> t:
      +at = path.eq.first(fs)
      packs.eq.pick(String.is_empty(at), hash, at, packs.eq(t))

# the reason a lock that is not `lockable` gives: the package and path when a
# path holds `=`, which is the one case a clean-looking lock hides
def lockable.pick(none: Bool, why: String) -> String:
  match none:
    case True{}:
      "ez: ez.lock.toml cannot be written: a hash repeats, or a hash, path or value holds a quote, a backslash or a control character"
    case False{}:
      why

def lockable.why(ps: List<&2, L.Pack>) -> String:
  +why = packs.eq(ps)
  lockable.pick(String.is_empty(why), why)

# whether every name the lock records can be written so that it reads back:
# a name is written as a quoted key and its hash as a value, the way a
# package's file is, so it is held to what a file is held to
def names.ok(ns: List<&2, L.Name>) -> Bool:
  +fs = L.name.files(ns)
  Bool.and(paths.ok(fs), clean.all(file.values(fs)))

# and so is a hub tool's closure, its hashes one value
def closures.ok(cs: List<&2, L.Closure>) -> Bool:
  +fs = L.closure.files(cs)
  Bool.and(paths.ok(fs), clean.all(file.values(fs)))

# whether a lock with names can be written so that it reads back
def lockable.named(
  ns: List<&2, L.Name>,
  cs: List<&2, L.Closure>,
  ps: List<&2, L.Pack>,
  pn: L.Pins,
  hub: String
) -> Bool:
  Bool.and(Bool.and(names.ok(ns), closures.ok(cs)), lockable(ps, pn, hub))

# the reason a lock with names that is not lockable gives
def lockable.why.pick(ok: Bool, ps: List<&2, L.Pack>) -> String:
  match ok:
    case True{}:
      lockable.why(ps)
    case False{}:
      "ez: ez.lock.toml cannot be written: a name, or the hash recorded for it, holds `=`, a quote, a backslash or a control character"

def lockable.why.named(ns: List<&2, L.Name>, ps: List<&2, L.Pack>) -> String:
  lockable.why.pick(names.ok(ns), ps)

# ---------------------------------------------------------------------------
# the names a lock needs

# a name, when it is the first the search wants, or the rest's
def names.missing.pick(gone: Bool, +nv: String, rest: Unit -> String) -> String:
  match gone:
    case True{}:
      nv
    case False{}:
      rest(Unit{})

# the first name of a list the hub rules out, or "" when it rules them all in
def names.ruled(nvs: List<&2, String>) -> String:
  match nvs:
    case []:
      ""
    case +h <> t:
      names.missing.pick(Bool.not(K.name.ok(h)), h, _u => names.ruled(t))

# the first name of a list the table does not resolve, or "" when it
# resolves them all
def names.missing(+ns: List<&2, L.Name>, nvs: List<&2, String>) -> String:
  match nvs:
    case []:
      ""
    case +h <> t:
      names.missing.pick(String.is_empty(L.name.find(ns, h)), h, _u => names.missing(ns, t))

# why a name nothing resolved stops the lock: what its answer said, or that
# it was never asked
def names.open.why(found: Look, +nv: String) -> String:
  match found:
    case Found{v}:
      match v:
        case W.No{why}:
          refused.why(nv, why)
        case _:
          "ez: " ++ nv ++ " was never resolved, so there is nothing to lock it from"
    case Absent{}:
      "ez: " ++ nv ++ " was never resolved, so there is nothing to lock it from"

# another version of a package among the names ez.toml records, "" for none
def names.sibling(ns: List<&2, L.Name>, +part: String) -> String:
  match ns:
    case []:
      ""
    case L.Name{+nv, _hash} <> t:
      names.missing.pick(String.eq(Named.hub.part(nv), part), nv, _u => names.sibling(t, part))

# what to run for a name ez.toml does not record. An add replaces the version
# ez.toml has, so when there is one, it says how to keep both, and how to go
# to the version ez.toml has: an add moves the imports only from the version
# ez.toml records, so an edited ez.toml has to go back first.
def names.unledgered.run(+nv: String, +old: String) -> String:
  Bool.pick(String, String.is_empty(old),
    " records no dependency by that name; run `ez add " ++ nv ++ "`",
    " records " ++ old ++ "; run `ez add " ++ nv ++ " --rename <name>` to keep both, or `ez add " ++
      nv ++ "` to replace it. To move the imports to " ++ old ++ ", put " ++ nv ++
      " back in ez.toml and run `ez add " ++ old ++ "`")

# why a name the project imports and ez.toml does not record stops the lock
def names.unledgered.why(+nv: String, lns: List<&2, L.Name>) -> String:
  "ez: " ++ nv ++ " is imported, and ez.toml" ++
    names.unledgered.run(nv, names.sibling(lns, Named.hub.part(nv)))

# a reason, or when there is none the next one, looked at only then
def why.then.at(none: Bool, why: String, rest: Unit -> String) -> String:
  match none:
    case True{}:
      rest(Unit{})
    case False{}:
      why

def why.then(+why: String, rest: Unit -> String) -> String:
  why.then.at(String.is_empty(why), why, rest)

# no reason when no name is at fault, and the fault's otherwise
def why.missing.at(none: Bool, reason: Unit -> String) -> String:
  match none:
    case True{}:
      ""
    case False{}:
      reason(Unit{})

def why.missing(+nv: String, reason: Unit -> String) -> String:
  why.missing.at(String.is_empty(nv), reason)

# why the names a lock needs stop it, or "" when they do not: a name the hub
# rules out, as bend refuses it; a name the project imports that ez.toml does
# not record, which is the lock's own rule, since only a dependency ez.toml
# records vouches for where a name came from; and a name nothing resolved
def names.why(
  +lns: List<&2, L.Name>,
  +ns: List<&2, L.Name>,
  +js: List<&2, W.Judged>,
  +roots: List<&2, String>,
  +need: List<&2, String>
) -> String:
  +bad = names.ruled(need)
  why.then(why.missing(bad, _u => K.unnamed.why(bad)), _v =>
    why.then(why.missing(names.missing(lns, roots), _w =>
        names.unledgered.why(names.missing(lns, roots), lns)), _x =>
      why.missing(names.missing(ns, need), _y =>
        names.open.why(look(js, names.missing(ns, need)), names.missing(ns, need)))))

# ---------------------------------------------------------------------------
# the lock's text, or why there is none

# what a plain lock decides: the text of ez.lock.toml, or why it refuses
type Doc is Data:
  Doc{text: String}
  Stop{why: String}

# a lock that can be written, written, with the names it resolved
def doc.lockable(
  ok: Bool,
  +ns: List<&2, L.Name>,
  +cs: List<&2, L.Closure>,
  +hub: String,
  packs: List<&2, L.Pack>,
  pn: L.Pins
) -> Doc:
  match ok:
    case True{}:
      Doc{L.render.names(ns, cs, pn, hub, packs)}
    case False{}:
      Stop{lockable.why.named(ns, packs)}

# a walk with nothing left to ask is the lock. One that still has a question
# is a World the interpreter did not finish, and is refused rather than
# guessed at.
def doc.asks(
  asks: List<&2, String>,
  +ns: List<&2, L.Name>,
  +cs: List<&2, L.Closure>,
  +hub: String,
  +packs: List<&2, L.Pack>,
  +pn: L.Pins
) -> Doc:
  match asks:
    case []:
      doc.lockable(lockable.named(ns, cs, packs, pn, hub), ns, cs, hub, packs, pn)
    case h <> _t:
      Stop{"ez: " ++ h ++ " was never read, so there is nothing to lock it from"}

# the names settled: a name that stops the lock stops it, and otherwise the
# lock records each name it needed with the hash the table gives it, and each
# hub tool with its closure
def doc.named(
  clean: Bool,
  why: String,
  asks: List<&2, String>,
  +ns: List<&2, L.Name>,
  +cs: List<&2, L.Closure>,
  +hub: String,
  packs: List<&2, L.Pack>,
  pn: L.Pins
) -> Doc:
  match clean:
    case True{}:
      doc.asks(asks, ns, cs, hub, packs, pn)
    case False{}:
      Stop{why}

# a refusal wins over everything after it
def doc.bad.with(
  +fr: Fronts,
  clean: Bool,
  +bad: String,
  asks: List<&2, String>,
  +led: M.Read,
  +ns: List<&2, L.Name>,
  +js: List<&2, W.Judged>,
  +packs: List<&2, L.Pack>
) -> Doc:
  match clean:
    case True{}:
      +named = fronts.named(fr)
      +need = List.append(&2, String, named, named.far(led, js, packs))
      +rs = reaches(ns, js, L.ledger.tools(led))
      +why = why.then(names.why(L.ledger.names(led), ns, js, named, need), _u => reaches.why(rs))
      doc.named(String.is_empty(why), why, asks, L.name.pairs(ns, need), closures(rs), M.hub_of(led), packs,
        L.pins(led))
    case False{}:
      Stop{bad}

def doc.bad(
  clean: Bool,
  +bad: String,
  asks: List<&2, String>,
  +led: M.Read,
  +listing: W.Listing,
  +ns: List<&2, L.Name>,
  +js: List<&2, W.Judged>,
  +packs: List<&2, L.Pack>
) -> Doc:
  doc.bad.with(fronts(listing), clean, bad, asks, led, ns, js, packs)

# the walk's result
def doc.walk.with(+fr: Fronts, wk: Walk, +led: M.Read, +ns: List<&2, L.Name>, +js: List<&2, W.Judged>) -> Doc:
  Walk{_queue, packs, asks, +bad} = wk
  doc.bad.with(fr, String.is_empty(bad), bad, asks, led, ns, js, packs)

def doc.walk(wk: Walk, +led: M.Read, +listing: W.Listing, +ns: List<&2, L.Name>, +js: List<&2, W.Judged>) -> Doc:
  doc.walk.with(fronts(listing), wk, led, ns, js)

# a tool pin a plain lock would have to fill stops it before the walk counts
def doc.gap.with(
  +fr: Fronts,
  clean: Bool,
  +gap: String,
  wk: Walk,
  +led: M.Read,
  +ns: List<&2, L.Name>,
  +js: List<&2, W.Judged>
) -> Doc:
  match clean:
    case True{}:
      doc.walk.with(fr, wk, led, ns, js)
    case False{}:
      Stop{gap}

def doc.gap(
  clean: Bool,
  +gap: String,
  wk: Walk,
  +led: M.Read,
  +listing: W.Listing,
  +ns: List<&2, L.Name>,
  +js: List<&2, W.Judged>
) -> Doc:
  doc.gap.with(fronts(listing), clean, gap, wk, led, ns, js)

# plain `ez lock` over a parsed ledger
def decide.led.with(+fr: Fronts, +led: M.Read, +listing: W.Listing, +js: List<&2, W.Judged>) -> Doc:
  +gap = need.why(led)
  +ns = table(led, js)
  doc.gap.with(fr, String.is_empty(gap), gap, walk.of.with(fr, led, listing, ns, js), led, ns, js)

def decide.led(+led: M.Read, +listing: W.Listing, +js: List<&2, W.Judged>) -> Doc:
  decide.led.with(fronts(listing), led, listing, js)

# an upgrade that refused, or still asks, stops the lock before anything else
def decide.stop.with(
  +fr: Fronts,
  clean: Bool,
  +stop: String,
  +led: M.Read,
  listing: W.Listing,
  +js: List<&2, W.Judged>
) -> Doc:
  match clean:
    case True{}:
      decide.led.with(fr, led, listing, js)
    case False{}:
      Stop{stop}

def decide.stop(clean: Bool, +stop: String, +led: M.Read, +listing: W.Listing, +js: List<&2, W.Judged>) -> Doc:
  decide.stop.with(fronts(listing), clean, stop, led, listing, js)

# `ez lock` over what the lock may depend on
def decide.with(+fr: Fronts, ins: W.Inputs) -> Doc:
  W.Inputs{+ledger, +stop, listing, +js} = ins
  decide.stop.with(fr, String.is_empty(stop), stop, ledger, listing, js)

# `ez lock` over what the lock may depend on, the listing's names read here
def decide(ins: W.Inputs) -> Doc:
  W.Inputs{ledger, stop, +listing, js} = ins
  decide.with(fronts(listing), W.Inputs{ledger, stop, listing, js})

# ---------------------------------------------------------------------------
# the plan

# where a package is laid: `.ez/lib`, which is committed for a vendored
# dependency, `$BEND_LIB`, which is a cache, or `<dir>/.ez/lib`, the committed
# trees of the workspace root at `dir`, where `ez add` and `ez remove` in a
# workspace lay the root lock's (ws/relock.bend)
type Place is Data:
  Committed{}
  Cache{}
  Under{dir: String}

# one thing the interpreter does. A `Lay` writes each file under
# `<place>/<hash>`, in order; the manifest comes last, so a tree that has one
# is a tree that finished. A `Drop` removes `.ez/lib/<hash>`, a committed tree
# an upgrade moved off. A `Name` writes `$BEND_LIB/names/<nv>` holding the
# hash and a newline, the file bend reads a name's hash from before it would
# ask the hub (laws/NameFilesLaid.bend). A `Say` is a line a person is told.
type Effect is Data:
  Write{path: String, text: String}
  Lay{place: Place, hash: String, files: List<&2, W.Source>}
  Drop{hash: String}
  Say{text: String}
  Name{nv: String, hash: String}

# how the command ends: exit 0, or exit 1 with the reason
type Outcome is Data:
  Success{}
  Refused{why: String}

# the effects, in order, and how the command ends after them
type Plan is Data:
  Plan{effects: List<&2, Effect>, outcome: Outcome}

# the status a command exits with (laws/ExitStatusSaysFailure.bend): 0 when
# it succeeds, 1 when it refuses. Every planner's plan ends with an Outcome,
# and the interpreter exits with this status of it (`Run.end`), so this is
# the one place the mapping lives.
def status(outcome: Outcome) -> U32:
  match outcome:
    case Success{}:
      0
    case Refused{_why}:
      1

# the status of a command that refused, or did not
def status.of(refused: Bool) -> U32:
  Bool.pick(U32, refused, 1, 0)

# what a command that ends is said to have ended on: nothing when it
# succeeded, and the reason when it refused
def why(outcome: Outcome) -> String:
  match outcome:
    case Success{}:
      ""
    case Refused{why}:
      why

# the status a plan ends with
def code(pl: Plan) -> U32:
  Plan{_es, o} = pl
  status(o)

# one of the upgrade's questions, as the upgrade looks its answer up (`ask`,
# with the source the ledger records) and as git is asked it (`git`, with
# that source anchored at the directory the lock runs in, `Up.anchor`). The
# interpreter answers `git` and records the answer under `ask`.
type Query is Data:
  Query{ask: Up.Ask, git: Up.Ask}

# the questions still open, the lock's and the upgrade's, or the plan once
# there are none. The lock's are about packages, and, apart from them, about
# names: the lock being rewritten, and what the hub says a name names.
type Step is Data:
  Asking{asks: List<&2, W.Ask>, ups: List<&2, Query>, names: List<&2, W.Ask>}
  Run{plan: Plan}

# what a plan leaves at one path: nothing written, or this text
type Wrote is Data:
  Kept{}
  Put{text: String}

# the lock's path, which is fixed
def lockfile() -> String:
  "ez.lock.toml"

# every hash whose package was fetched for this lock, cloned or served by the
# hub: those are the trees a lock lays under BEND_LIB for the build that
# follows. One read from BEND_LIB is there already.
def fetched.how(how: W.How, +hash: String) -> List<&2, String>:
  match how:
    case W.Lib{}:
      []
    case W.Clone{_nar}:
      [hash]
    case W.Served{held}:
      Bool.pick(List<&2, String>, held, [], [hash])

def fetched.one(+hash: String, answer: W.Answer) -> List<&2, String>:
  match answer:
    case W.Miss{_why}:
      []
    case W.Got{how, _manifest, _ss}:
      fetched.how(how, hash)
    case W.Said{_text}:
      []
    case W.Locked{_text}:
      []

# every hash fetched, in the order they were answered
def fetched(rs: List<&2, W.Reply>) -> List<&2, String>:
  match rs:
    case []:
      []
    case W.Reply{ask, answer} <> t:
      List.append(&2, String, fetched.one(W.ask.hash(ask), answer), fetched(t))

# where a tree is laid: under `.ez/lib`, committed, when the ledger the lock
# is made from vendors its hash, and under BEND_LIB otherwise
def place.of(vend: Bool) -> Place:
  match vend:
    case True{}:
      Committed{}
    case False{}:
      Cache{}

# a checked tree laid, ahead of what follows: its files with their texts,
# then the manifest of those texts, which is the manifest whose name the
# verdict checked (`W.body.laid`)
def lay.verdict(verdict: W.Verdict, place: Place, +hash: String, rest: List<&2, Effect>) -> List<&2, Effect>:
  match verdict:
    case W.No{_why}:
      rest
    case W.Ok{fs, ss}:
      +ls = W.laid(fs, ss)
      Lay{place, hash, List.append(&2, W.Source, ls,
        [W.Source{"manifest", W.manifest(ls)}])} <> rest
    case W.Named{_ns}:
      rest

def lay.pick(hit: Bool, verdict: W.Verdict, place: Place, +hash: String, rest: List<&2, Effect>) -> List<&2, Effect>:
  match hit:
    case True{}:
      lay.verdict(verdict, place, hash, rest)
    case False{}:
      rest

# every fetched tree that passed its checks, laid ahead of what follows. `vs`
# are the hashes committed under `.ez/lib`; a plain lock has none, and lays
# every tree in the cache.
def lays(
  +cs: List<&2, String>,
  +vs: List<&2, String>,
  js: List<&2, W.Judged>,
  rest: List<&2, Effect>
) -> List<&2, Effect>:
  match js:
    case []:
      rest
    case W.Judged{+h, v} <> t:
      lay.pick(L.seen.holds(cs, h), v, place.of(L.seen.holds(vs, h)), h,
        lays(cs, vs, t, rest))

# a names file for every name a lock records, ahead of what follows, so bend
# reads each name's hash from BEND_LIB and never asks the hub for it
def names.lay(ns: List<&2, L.Name>, rest: List<&2, Effect>) -> List<&2, Effect>:
  match ns:
    case []:
      rest
    case L.Name{nv, hash} <> t:
      Name{nv, hash} <> names.lay(t, rest)

# the lines a person is told, ahead of what follows
def says.of(ss: List<&2, String>, rest: List<&2, Effect>) -> List<&2, Effect>:
  match ss:
    case []:
      rest
    case h <> t:
      Say{h} <> says.of(t, rest)

# the lines a list of effects says, in order
def said.in(es: List<&2, Effect>) -> List<&2, String>:
  match es:
    case []:
      []
    case e <> t:
      match e:
        case Say{text}:
          text <> said.in(t)
        case _:
          said.in(t)

# the lines a plan says, in order, which is what a person is told
def said(pl: Plan) -> List<&2, String>:
  Plan{es, _outcome} = pl
  said.in(es)

# the files the upgrade writes, in order, ahead of what follows
def edits.of(es: List<&2, Up.Edit>, rest: List<&2, Effect>) -> List<&2, Effect>:
  match es:
    case []:
      rest
    case Up.Edit{at, text} <> t:
      Write{at, text} <> edits.of(t, rest)

# the committed trees the upgrade moved off, removed ahead of what follows
def drops.of(ds: List<&2, String>, rest: List<&2, Effect>) -> List<&2, Effect>:
  match ds:
    case []:
      rest
    case h <> t:
      Drop{h} <> drops.of(t, rest)

# the plan for what was decided. A refusal has no effect at all, so a refused
# lock, plain or upgrade, writes nothing, lays nothing and removes nothing; its
# reason is how it ends. A lock that is made runs, in order: what a person is
# told, the trees laid, a names file for every name the lock records (read
# back from the lock's own text, so the files and the lock never disagree),
# the upgrade's files (ez.toml once, `.gitignore`, the rewritten sources), the
# committed trees removed, and the lock last. A plain lock has only the
# trees, the names and the lock.
def made(+nx: Up.Next, cs: List<&2, String>, js: List<&2, W.Judged>, doc: Doc) -> Plan:
  match doc:
    case Doc{+text}:
      Plan{says.of(Up.next.says(nx),
        lays(cs, Up.next.vends(nx), js, names.lay(L.names.read(text),
          edits.of(Up.next.edits(nx),
            edits.of(Up.edit.sources(Up.next.found(nx), Up.next.swaps(nx)),
              drops.of(Up.next.drops(nx), [Write{lockfile(), text}])))))), Success{}}
    case Stop{why}:
      Plan{[], Refused{why}}

# `ez lock` once the upgrade decided: every package checked once, and the plan
def plan.of(+nx: Up.Next, listing: W.Listing, +replies: List<&2, W.Reply>) -> Plan:
  +js = W.judged.of(nx, replies)
  made(nx, fetched(W.replies.of(nx, replies)), js,
    decide(W.Inputs{Up.next.model(nx), Up.next.stop(nx), W.listing.of(nx, listing), js}))

# `ez lock` over a World
def plan(world: W.World) -> Plan:
  W.World{args, +ledger, listing, replies, ups} = world
  plan.of(W.next(args, ledger, ups), listing, replies)

# whether what was decided is a refusal
def refuses.doc(doc: Doc) -> Bool:
  match doc:
    case Doc{_text}:
      False{}
    case Stop{_why}:
      True{}

# whether `ez lock` refuses on a World
def refuses(world: W.World) -> Bool:
  refuses.doc(decide(W.inputs(world)))

# the packages `ez lock` resolves once the upgrade decided
def packs.of(+nx: Up.Next, listing: W.Listing, replies: List<&2, W.Reply>) -> List<&2, L.Pack>:
  +js = W.judged.of(nx, replies)
  walk.packs(walk.of(Up.next.model(nx), W.listing.of(nx, listing),
    table(Up.next.model(nx), js), js))

# the packages `ez lock` resolves on a World, which are the packages its lock
# renders when it writes one
def packs(world: W.World) -> List<&2, L.Pack>:
  W.World{args, +ledger, listing, replies, ups} = world
  packs.of(W.next(args, ledger, ups), listing, replies)

# the ledger model an upgrade renders into ez.toml; ez.toml as it was when
# the upgrade refuses, still asks, or moves nothing, and for a plain lock.
# The upgrade's decisions (laws/UpgradeMovesHub.bend,
# laws/UpgradeRevMovesForward.bend, laws/UpgradeOnlyNamedPackage.bend and
# laws/UpgradeTagFollows.bend) are stated over it, and hold of ez.toml's
# bytes, which read back as it (laws/WrittenLedgerReadsBack.bend).
def ledger.next(world: W.World) -> M.Read:
  W.World{args, +ledger, _listing, _replies, ups} = world
  Up.next.model(W.next(args, ledger, ups))

# ---------------------------------------------------------------------------
# what a plan writes

# one effect's part in what a path is left holding, with what the effects
# after it leave already known. A later write wins.
def put.one(effect: Effect, +path: String, rest: Wrote) -> Wrote:
  match effect:
    case Write{at, text}:
      match rest:
        case Kept{}:
          Bool.pick(Wrote, String.eq(at, path), Put{text}, Kept{})
        case Put{later}:
          Put{later}
    case Lay{_place, _hash, _files}:
      rest
    case Drop{_hash}:
      rest
    case Say{_text}:
      rest
    case Name{_nv, _hash}:
      rest

# what a list of effects leaves at a path
def put.in(es: List<&2, Effect>, +path: String) -> Wrote:
  match es:
    case []:
      Kept{}
    case e <> t:
      put.one(e, path, put.in(t, path))

# what a plan leaves at a path
def put.plan(pl: Plan, +path: String) -> Wrote:
  Plan{es, _outcome} = pl
  put.in(es, path)

# the bytes `ez lock` writes to a path on a World, or Kept when it writes
# none
def put(world: W.World, +path: String) -> Wrote:
  put.plan(plan(world), path)

# whether an effect writes, lays or removes anything
def writes.one(effect: Effect) -> Bool:
  match effect:
    case Write{_at, _text}:
      True{}
    case Lay{_place, _hash, _files}:
      True{}
    case Drop{_hash}:
      True{}
    case Say{_text}:
      False{}
    case Name{_nv, _hash}:
      True{}

# whether a plan writes, lays or removes anything
def writes.in(es: List<&2, Effect>) -> Bool:
  match es:
    case []:
      False{}
    case e <> t:
      +rest = writes.in(t)
      Bool.or(writes.one(e), rest)

# whether a plan writes, lays or removes anything at all
def writes(pl: Plan) -> Bool:
  Plan{es, _outcome} = pl
  writes.in(es)

# ---------------------------------------------------------------------------
# the trees a plan lays, named (laws/LaidTreeNamedByManifest.bend). Law
# vocabulary for `ez lock`, `ez add` and `ez fetch`, which lay trees through
# the same effect.

# every file of a tree but the last, which a `Lay` writes as the manifest
def front(fs: List<&2, W.Source>) -> List<&2, W.Source>:
  match fs:
    case []:
      []
    case h <> t:
      match t:
        case []:
          []
        case h2 <> t2:
          h <> front(h2 <> t2)

# a file's text
def text.of(src: W.Source) -> String:
  W.Source{_at, text} = src
  text

# the last file's text, "" for no file
def last(fs: List<&2, W.Source>) -> String:
  match fs:
    case []:
      ""
    case h <> t:
      match t:
        case []:
          text.of(h)
        case h2 <> t2:
          last(h2 <> t2)

# whether a laid tree is named by the manifest of the texts it lays: its
# last file is the manifest of the others, each weighed by its own text,
# and its hash is the `0x` name of that manifest
def lay.named(+hash: String, +fs: List<&2, W.Source>) -> Bool:
  +sums = K.files_of(W.weighs(front(fs)))
  Bool.and(String.eq(hash, K.hash_of(sums)), String.eq(last(fs), K.manifest_of(sums)))

# whether an effect that lays a tree lays a named one
def lays.one(effect: Effect) -> Bool:
  match effect:
    case Lay{_place, hash, fs}:
      lay.named(hash, fs)
    case _:
      True{}

# whether every tree a list of effects lays is named by its manifest
def lays.named(es: List<&2, Effect>) -> Bool:
  match es:
    case []:
      True{}
    case h <> t:
      +rest = lays.named(t)
      Bool.and(lays.one(h), rest)

# the effects of a plan
def effects(pl: Plan) -> List<&2, Effect>:
  Plan{es, _outcome} = pl
  es

# ---------------------------------------------------------------------------
# what is still to ask

# an answer as far as `wants` needs it: the texts it may import from, taken
# as they are and not checked, or the miss
def scan.one(+hash: String, +hub: String, answer: W.Answer) -> W.Verdict:
  match answer:
    case W.Miss{why}:
      W.No{why}
    case W.Got{_how, _manifest, ss}:
      W.Ok{[], ss}
    case W.Said{text}:
      W.said(hash, hub, text)
    case W.Locked{text}:
      W.locked(text)

# the hub a question names, "" for the lock's
def ask.hub(ask: W.Ask) -> String:
  match ask:
    case W.Pkg{_hash, _src, hub}:
      hub
    case W.Name{_nv, hub}:
      hub
    case W.Lock{}:
      ""

# every reply, scanned
def scan(rs: List<&2, W.Reply>) -> List<&2, W.Judged>:
  match rs:
    case []:
      []
    case W.Reply{+ask, answer} <> t:
      W.Judged{W.ask.hash(ask), scan.one(W.ask.hash(ask), ask.hub(ask), answer)} <> scan(t)

# a package's source as git is to read it: a path anchored at the directory
# the lock runs in (`Path.anchor`), and a URL or an absolute path as it is. A
# hub package names no source. The lock records the source as the ledger
# gives it; only the question carries this.
def anchor.src(+here: String, src: L.Src) -> L.Src:
  match src:
    case L.Hub{}:
      L.Hub{}
    case L.Git{url, rev, entry, root, nar, tag}:
      L.Git{Path.anchor(here, url), rev, entry, root, nar, tag}
    case L.Member{path, entry}:
      L.Member{path, entry}

# each hash still to ask about, as the question for it, with its source
# anchored
def asks.of(hs: List<&2, String>, +here: String, +orgs: List<&2, L.Origin>, +hub: String) -> List<&2, W.Ask>:
  match hs:
    case []:
      []
    case +h <> t:
      W.Pkg{h, anchor.src(here, L.origin(orgs, h)), hub} <> asks.of(t, here, orgs, hub)

# nothing more is asked once the lock is known to refuse
def wants.bad(
  clean: Bool,
  hs: List<&2, String>,
  +here: String,
  +orgs: List<&2, L.Origin>,
  +hub: String
) -> List<&2, W.Ask>:
  match clean:
    case True{}:
      asks.of(List.reverse(&2, String, hs), here, orgs, hub)
    case False{}:
      []

def wants.walk(wk: Walk, +here: String, +orgs: List<&2, L.Origin>, +hub: String) -> List<&2, W.Ask>:
  Walk{_queue, _packs, hs, +bad} = wk
  wants.bad(String.is_empty(bad), hs, here, orgs, hub)

def wants.gap(clean: Bool, wk: Walk, +here: String, +orgs: List<&2, L.Origin>, +hub: String) -> List<&2, W.Ask>:
  match clean:
    case True{}:
      wants.walk(wk, here, orgs, hub)
    case False{}:
      []

def wants.led(+here: String, +led: M.Read, listing: W.Listing, +js: List<&2, W.Judged>) -> List<&2, W.Ask>:
  wants.gap(String.is_empty(need.why(led)), walk.of(led, listing, table(led, js), js), here,
    L.ledger.read(led), M.hub_of(led))

# nothing is asked about packages while the upgrade refuses or still asks
def wants.stop(clean: Bool, +here: String, +led: M.Read, listing: W.Listing, js: List<&2, W.Judged>) -> List<&2, W.Ask>:
  match clean:
    case True{}:
      wants.led(here, led, listing, js)
    case False{}:
      []

# the package questions still open once the upgrade decided
def wants.of(+here: String, +nx: Up.Next, listing: W.Listing, replies: List<&2, W.Reply>) -> List<&2, W.Ask>:
  wants.stop(String.is_empty(Up.next.stop(nx)), here, Up.next.model(nx),
    W.listing.of(nx, listing), scan(W.replies.of(nx, replies)))

# the package questions a World still leaves open: every package the walk
# reaches that nothing has answered for yet. None once the lock is known to
# refuse, and none while the upgrade still asks.
def wants(world: W.World) -> List<&2, W.Ask>:
  W.World{+args, +ledger, listing, replies, ups} = world
  wants.of(W.here.of(args), W.next(args, ledger, ups), listing, replies)

# the upgrade's questions a World still leaves open; none for a plain lock
def wants.up(world: W.World) -> List<&2, Up.Ask>:
  W.World{args, +ledger, _listing, _replies, ups} = world
  Up.next.asks(W.next(args, ledger, ups))

# each of the upgrade's questions, with the question git is asked for it
def queries(+here: String, as: List<&2, Up.Ask>) -> List<&2, Query>:
  match as:
    case []:
      []
    case +h <> t:
      Query{h, Up.anchor(here, h)} <> queries(here, t)

# ---------------------------------------------------------------------------
# the names still to resolve

# a name kept among the ones to ask about when it is not one already kept
def names.once.put(dup: Bool, +nv: String, rest: List<&2, String>) -> List<&2, String>:
  match dup:
    case True{}:
      rest
    case False{}:
      nv <> rest

# every name of a list once, each where it first stands
def names.once(nvs: List<&2, String>, +seen: List<&2, String>) -> List<&2, String>:
  match nvs:
    case []:
      []
    case +h <> t:
      names.once.put(L.seen.holds(seen, h), h, names.once(t, h <> seen))

# whether nothing has answered for a key
def is.absent(found: Look) -> Bool:
  match found:
    case Absent{}:
      True{}
    case Found{_v}:
      False{}

# whether a name is still to be resolved: the hub rules it in, the table does
# not resolve it, the project does not import it (that one ez.toml must
# record, and the lock refuses it), and nothing has answered for it yet
def name.open(+ns: List<&2, L.Name>, +js: List<&2, W.Judged>, +roots: List<&2, String>, +nv: String) -> Bool:
  Bool.and(K.name.ok(nv), Bool.and(String.is_empty(L.name.find(ns, nv)),
    Bool.and(Bool.not(L.seen.holds(roots, nv)), is.absent(look(js, nv)))))

def names.open.put(open: Bool, +nv: String, rest: List<&2, String>) -> List<&2, String>:
  match open:
    case True{}:
      nv <> rest
    case False{}:
      rest

# every name of a list still to be resolved
def names.open(
  +ns: List<&2, L.Name>,
  +js: List<&2, W.Judged>,
  +roots: List<&2, String>,
  nvs: List<&2, String>
) -> List<&2, String>:
  match nvs:
    case []:
      []
    case +h <> t:
      names.open.put(name.open(ns, js, roots, h), h, names.open(ns, js, roots, t))

# each name as the question the hub is asked about it
def names.asked(+hub: String, nvs: List<&2, String>) -> List<&2, W.Ask>:
  match nvs:
    case []:
      []
    case h <> t:
      W.Name{h, hub} <> names.asked(hub, t)

# the questions for the names still open: none when there are none; the lock
# being rewritten first, since a name it records is not put to the hub
# (laws/ResolvedNotAsked.bend); and then each name the lock does not record,
# once
def names.ask.lock(read: Bool, +hub: String, nvs: List<&2, String>) -> List<&2, W.Ask>:
  match read:
    case True{}:
      names.asked(hub, names.once(nvs, []))
    case False{}:
      [W.Lock{}]

def names.ask(+hub: String, +js: List<&2, W.Judged>, nvs: List<&2, String>) -> List<&2, W.Ask>:
  match nvs:
    case []:
      []
    case h <> t:
      names.ask.lock(Bool.not(is.absent(look(js, W.lockfile()))), hub, h <> t)

def names.wants.bad(
  clean: Bool,
  +led: M.Read,
  listing: W.Listing,
  +ns: List<&2, L.Name>,
  +js: List<&2, W.Judged>,
  packs: List<&2, L.Pack>
) -> List<&2, W.Ask>:
  match clean:
    case True{}:
      names.ask(M.hub_of(led), js,
        names.open(ns, js, roots.named(listing.files(listing)), named.far(led, js, packs)))
    case False{}:
      []

# the name questions of a walk, which ask nothing once the lock is known to
# refuse
def names.wants.walk(
  wk: Walk,
  +led: M.Read,
  +listing: W.Listing,
  +ns: List<&2, L.Name>,
  +js: List<&2, W.Judged>
) -> List<&2, W.Ask>:
  Walk{_queue, packs, _asks, +bad} = wk
  names.wants.bad(String.is_empty(bad), led, listing, ns, js, packs)

def names.wants.gap(clean: Bool, +led: M.Read, +listing: W.Listing, +js: List<&2, W.Judged>) -> List<&2, W.Ask>:
  match clean:
    case True{}:
      +ns = table(led, js)
      names.wants.walk(walk.of(led, listing, ns, js), led, listing, ns, js)
    case False{}:
      []

def names.wants.stop(clean: Bool, +led: M.Read, listing: W.Listing, +js: List<&2, W.Judged>) -> List<&2, W.Ask>:
  match clean:
    case True{}:
      names.wants.gap(String.is_empty(need.why(led)), led, listing, js)
    case False{}:
      []

# the name questions still open once the upgrade decided, over the answers
# scanned as `wants` scans them
def names.wants.of(+nx: Up.Next, listing: W.Listing, replies: List<&2, W.Reply>) -> List<&2, W.Ask>:
  names.wants.stop(String.is_empty(Up.next.stop(nx)), Up.next.model(nx),
    W.listing.of(nx, listing), scan(W.replies.of(nx, replies)))

# the name questions a World still leaves open: for every name a package the
# walk reaches imports, that ez.toml does not record and nothing has
# answered for yet, the lock being rewritten, and once it is read, the hub
def wants.names(world: W.World) -> List<&2, W.Ask>:
  W.World{+args, +ledger, listing, replies, ups} = world
  names.wants.of(W.next(args, ledger, ups), listing, replies)

# ---------------------------------------------------------------------------
# a round's questions, taken from one walk

# a text of a package, kept unless it imports no package
def importer.put(gone: Bool, text: String, rest: List<&2, String>) -> List<&2, String>:
  match gone:
    case True{}:
      rest
    case False{}:
      text <> rest

# the texts of a package that import a package, which are all a walk reads of
# it
def importers(ss: List<&2, String>) -> List<&2, String>:
  match ss:
    case []:
      []
    case +h <> t:
      importer.put(unpacked(K.header(h)), h, importers(t))

def lean.verdict(verdict: W.Verdict) -> W.Verdict:
  match verdict:
    case W.Ok{fs, ss}:
      W.Ok{fs, importers(ss)}
    case W.No{why}:
      W.No{why}
    case W.Named{names}:
      W.Named{names}

# the answers with only the texts a walk reads. A round reads the imports of
# every package it walks more than once, and most texts import none.
def lean(js: List<&2, W.Judged>) -> List<&2, W.Judged>:
  match js:
    case []:
      []
    case W.Judged{hash, v} <> t:
      W.Judged{hash, lean.verdict(v)} <> lean(t)

# what a round still asks: about packages, and about names
type Open is Data:
  Open{pkgs: List<&2, W.Ask>, names: List<&2, W.Ask>}

# nothing more is asked once the lock is known to refuse
def open.bad.with(
  +fr: Fronts,
  clean: Bool,
  hs: List<&2, String>,
  packs: List<&2, L.Pack>,
  +here: String,
  +led: M.Read,
  +ns: List<&2, L.Name>,
  +js: List<&2, W.Judged>
) -> Open:
  match clean:
    case True{}:
      +hub = M.hub_of(led)
      Open{asks.of(List.reverse(&2, String, hs), here, L.ledger.read(led), hub),
        names.ask(hub, js, names.open(ns, js, fronts.named(fr), named.far(led, js, packs)))}
    case False{}:
      Open{[], []}

def open.bad(
  clean: Bool,
  hs: List<&2, String>,
  packs: List<&2, L.Pack>,
  +here: String,
  +led: M.Read,
  +listing: W.Listing,
  +ns: List<&2, L.Name>,
  +js: List<&2, W.Judged>
) -> Open:
  open.bad.with(fronts(listing), clean, hs, packs, here, led, ns, js)

# the questions one walk leaves open
def open.walk.with(
  +fr: Fronts,
  wk: Walk,
  +here: String,
  +led: M.Read,
  +ns: List<&2, L.Name>,
  +js: List<&2, W.Judged>
) -> Open:
  Walk{_queue, packs, hs, +bad} = wk
  open.bad.with(fr, String.is_empty(bad), hs, packs, here, led, ns, js)

def open.walk(
  wk: Walk,
  +here: String,
  +led: M.Read,
  +listing: W.Listing,
  +ns: List<&2, L.Name>,
  +js: List<&2, W.Judged>
) -> Open:
  open.walk.with(fronts(listing), wk, here, led, ns, js)

def open.gap.with(
  +fr: Fronts,
  clean: Bool,
  +here: String,
  +led: M.Read,
  +listing: W.Listing,
  +js: List<&2, W.Judged>
) -> Open:
  match clean:
    case True{}:
      +ns = table(led, js)
      open.walk.with(fr, walk.of.with(fr, led, listing, ns, js), here, led, ns, js)
    case False{}:
      Open{[], []}

def open.gap(clean: Bool, +here: String, +led: M.Read, +listing: W.Listing, +js: List<&2, W.Judged>) -> Open:
  open.gap.with(fronts(listing), clean, here, led, listing, js)

# nothing is asked while the upgrade refuses or still asks
def open.stop.with(
  +fr: Fronts,
  clean: Bool,
  +here: String,
  +led: M.Read,
  listing: W.Listing,
  js: List<&2, W.Judged>
) -> Open:
  match clean:
    case True{}:
      open.gap.with(fr, String.is_empty(need.why(led)), here, led, listing, js)
    case False{}:
      Open{[], []}

def open.stop(clean: Bool, +here: String, +led: M.Read, +listing: W.Listing, js: List<&2, W.Judged>) -> Open:
  open.stop.with(fronts(listing), clean, here, led, listing, js)

# what `wants.of` and `names.wants.of` ask, from one walk
def open.of.with(
  +held: Maybe<&2, Fronts>,
  +here: String,
  +nx: Up.Next,
  +listing: W.Listing,
  replies: List<&2, W.Reply>
) -> Open:
  +moved = W.listing.of(nx, listing)
  open.stop.with(fronts.or(held, moved), String.is_empty(Up.next.stop(nx)), here, Up.next.model(nx),
    moved, lean(scan(W.replies.of(nx, replies))))

# and with the names read here
def open.of(+here: String, +nx: Up.Next, +listing: W.Listing, replies: List<&2, W.Reply>) -> Open:
  open.of.with(None{}, here, nx, listing, replies)

# what a World still asks
def open(world: W.World) -> Open:
  W.World{+args, +ledger, listing, replies, ups} = world
  open.of(W.here.of(args), W.next(args, ledger, ups), listing, replies)

# what a lock decides, the walk made on the texts it reads
def decide.lean(ins: W.Inputs) -> Doc:
  W.Inputs{ledger, stop, listing, js} = ins
  decide(W.Inputs{ledger, stop, listing, lean(js)})

# what a lock decides on a World
def decided(world: W.World) -> Doc:
  decide.lean(W.inputs(world))

# `plan.of`, the walk made on the texts it reads
def plan.lean.with(+held: Maybe<&2, Fronts>, +nx: Up.Next, +listing: W.Listing, +replies: List<&2, W.Reply>) -> Plan:
  +js = W.judged.of(nx, replies)
  +moved = W.listing.of(nx, listing)
  made(nx, fetched(W.replies.of(nx, replies)), js,
    decide.with(fronts.or(held, moved), W.Inputs{Up.next.model(nx), Up.next.stop(nx), moved, lean(js)}))

# and with the names read here
def plan.lean(+nx: Up.Next, +listing: W.Listing, +replies: List<&2, W.Reply>) -> Plan:
  plan.lean.with(None{}, nx, listing, replies)

# the package questions still open, or the name questions, or the plan once
# there are none
def step.names.with(
  +held: Maybe<&2, Fronts>,
  names: List<&2, W.Ask>,
  +nx: Up.Next,
  +listing: W.Listing,
  replies: List<&2, W.Reply>
) -> Step:
  match names:
    case []:
      Run{plan.lean.with(held, nx, listing, replies)}
    case h <> t:
      Asking{[], [], h <> t}

# and with the names read here
def step.names(names: List<&2, W.Ask>, +nx: Up.Next, +listing: W.Listing, replies: List<&2, W.Reply>) -> Step:
  step.names.with(None{}, names, nx, listing, replies)

def step.pkgs.with(
  +held: Maybe<&2, Fronts>,
  asks: List<&2, W.Ask>,
  names: List<&2, W.Ask>,
  +nx: Up.Next,
  +listing: W.Listing,
  replies: List<&2, W.Reply>
) -> Step:
  match asks:
    case []:
      step.names.with(held, names, nx, listing, replies)
    case h <> t:
      Asking{h <> t, [], names}

# and with the names read here
def step.pkgs(
  asks: List<&2, W.Ask>,
  names: List<&2, W.Ask>,
  +nx: Up.Next,
  +listing: W.Listing,
  replies: List<&2, W.Reply>
) -> Step:
  step.pkgs.with(None{}, asks, names, nx, listing, replies)

# a round's questions, or the plan
def step.open.with(
  +held: Maybe<&2, Fronts>,
  open: Open,
  +nx: Up.Next,
  +listing: W.Listing,
  replies: List<&2, W.Reply>
) -> Step:
  Open{pkgs, names} = open
  step.pkgs.with(held, pkgs, names, nx, listing, replies)

# and with the names read here
def step.open(open: Open, +nx: Up.Next, +listing: W.Listing, replies: List<&2, W.Reply>) -> Step:
  step.open.with(None{}, open, nx, listing, replies)

# the upgrade's questions first, since the packages the lock reads depend on
# where the pins move
def step.ups.with(
  +held: Maybe<&2, Fronts>,
  ups: List<&2, Up.Ask>,
  +here: String,
  +nx: Up.Next,
  +listing: W.Listing,
  +replies: List<&2, W.Reply>
) -> Step:
  match ups:
    case []:
      step.open.with(held, open.of.with(held, here, nx, listing, replies), nx, listing, replies)
    case h <> t:
      Asking{[], queries(here, h <> t), []}

# and with the names read here
def step.ups(
  ups: List<&2, Up.Ask>,
  +here: String,
  +nx: Up.Next,
  +listing: W.Listing,
  +replies: List<&2, W.Reply>
) -> Step:
  step.ups.with(None{}, ups, here, nx, listing, replies)

# what the interpreter does next on a World. The upgrade is decided once per
# round, and every answer of the round is read from that one decision.
def step(world: W.World) -> Step:
  W.World{+args, +ledger, +listing, +replies, ups} = world
  +nx = W.next(args, ledger, ups)
  step.ups(Up.next.asks(nx), W.here.of(args), nx, listing, replies)

# the names known of the files the lock reads: those of the listing as it was
# committed, unless the upgrade rewrites its import lines
def fronts.moved(ss: List<&2, Led.Swap>, held: Maybe<&2, Fronts>) -> Maybe<&2, Fronts>:
  match ss:
    case []:
      held
    case _h <> _t:
      None{}

# `step` for an interpreter that read the listing's names once and holds them
# (laws/LockReadsNamesOnce.bend)
def step.fronted(+fr: Fronts, world: W.World) -> Step:
  W.World{+args, +ledger, +listing, +replies, ups} = world
  +nx = W.next(args, ledger, ups)
  step.ups.with(fronts.moved(Up.next.swaps(nx), Some{fr}), Up.next.asks(nx), W.here.of(args), nx, listing,
    replies)

# where a place is
def place.dir(+lib: String, pl: Place) -> String:
  match pl:
    case Committed{}:
      ".ez/lib"
    case Cache{}:
      lib
    case Under{dir}:
      dir ++ "/.ez/lib"
