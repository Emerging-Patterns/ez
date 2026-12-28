# A tool the lock pins by a hub name is built from the package the lock gives
# that name. Nothing is asked of git. ez lays a project of its own under the
# cache, an ez.toml that names the package and a lock that is the package's
# closure and nothing else of the project's, so the tool is built with the
# packages it was locked with and is cached once for every project that pins
# it. Each of those packages is fetched from the hub, whatever else the
# project has it from. The file built is one of the package: the pin's `bin`,
# then its `entry`, then the file `--entry` names, then `main.bend`; one the
# lock does not record for the package is refused
# (laws/ToolBuiltFileChosen.bend), and so is a name the lock resolves to no
# package or records no closure for.
#
# also rests on: laws/HubToolLocked.bend, laws/FetchLaysTheLock.bend
import Base
import ../src/pkg/path.bend as Path
import ../src/toml/toml.bend as T
import ../src/ledger/manifest.bend as M
import ../src/lock/lock.bend as L
import ../src/lock/up.bend as Up
import ../src/lock/book.bend as Book
import ../src/lock/plan.bend as P
import ../src/ez/target.bend as Tgt
import ../src/tool/world.bend as TW
import ../src/tool/plan.bend as TP

# what a World still has to ask git. Law vocabulary.
def git.asks(verdict: TP.Verdict) -> List<&2, Up.Ask>:
  match verdict:
    case TP.Go{}:
      []
    case TP.Pending{_asks, ups}:
      ups
    case TP.Stop{_why}:
      []

# whether every package of a list is served by the hub. Law vocabulary.
def served(ps: List<&2, L.Pack>) -> Bool:
  match ps:
    case []:
      True{}
    case h <> t:
      +rest = served(t)
      Bool.and(L.src.served(L.pack.src(h)), rest)

# whether every name of a list names one of these packages. Law vocabulary.
def among(ns: List<&2, L.Name>, +hs: List<&2, String>) -> Bool:
  match ns:
    case []:
      True{}
    case L.Name{_nv, +hash} <> t:
      +rest = among(t, hs)
      Bool.and(L.seen.holds(hs, hash), rest)

# LAW: a name the project's ledger pins, that the lock pins by a hub name, is
# the package the lock gives that name, `ss` being the lock's tables
law hub_pin_src:
  for +w: TW.World
  for +m: M.Manifest
  for +ss: List<&2, T.Sect>
  for +nv: String
  for led: {TW.project(w) == M.Good{m} : M.Read}
  for named: {TP.unpinned(m, TW.target(w)) == False{} : Bool}
  for lock: {TW.lock(w) == Some{ss} : Maybe<&2, List<&2, T.Sect>>}
  for pinned: {String.is_empty(M.tool.name(TP.pin.in(ss, TW.target(w)))) == False{} : Bool}
  for held: {Book.tool.held("", M.tool.find(TP.tools.of(m), TW.target(w)), TP.pin.in(ss, TW.target(w)))
    == True{} : Bool}
  for hub: {M.tool.source(TP.pin.in(ss, TW.target(w))) == M.Hub{nv} : M.Source}
  {TP.src(w) == TP.HubPin{TW.target(w), nv, TP.hub.hash(ss, nv),
    TP.over.of(M.tool.bin(TP.pin.in(ss, TW.target(w))), M.tool.entry(TP.pin.in(ss, TW.target(w)))),
    TP.hub.slug(L.lock.hub(ss), nv)} : TP.Src}

# LAW: it is built, and its binary recorded, at that package's hash
law hub_pin_rev:
  for +w: TW.World
  for +n: String
  for +nv: String
  for +h: String
  for +o: String
  for +s: String
  for src: {TP.src(w) == TP.HubPin{n, nv, h, o, s} : TP.Src}
  {TP.rev(w) == h : String}

# LAW: under the cache by its hub and its name
law hub_pin_place:
  for +w: TW.World
  for +n: String
  for +nv: String
  for +h: String
  for +o: String
  for +s: String
  for src: {TP.src(w) == TP.HubPin{n, nv, h, o, s} : TP.Src}
  {TP.place(w) == Tgt.remote(nv, s) : Tgt.Place}

# LAW: from a file of that package, in the library its lock is fetched into
law hub_pin_file:
  for +w: TW.World
  for +n: String
  for +nv: String
  for +h: String
  for +o: String
  for +s: String
  for src: {TP.src(w) == TP.HubPin{n, nv, h, o, s} : TP.Src}
  {TP.over(w) == Path.join(".ez/lib/" ++ h, Tgt.file.of(o, TW.want(w))) : String}

# LAW: which is there when the lock records it for the package
law hub_pin_present:
  for +w: TW.World
  for +n: String
  for +nv: String
  for +h: String
  for +o: String
  for +s: String
  for src: {TP.src(w) == TP.HubPin{n, nv, h, o, s} : TP.Src}
  {TP.present(w) == TP.hub.has(TP.lock.sects(w), h, Tgt.file.of(o, TW.want(w))) : Bool}

# LAW: git is asked nothing on the way
law hub_pin_asks_no_git:
  for +w: TW.World
  for +n: String
  for +nv: String
  for +h: String
  for +o: String
  for +s: String
  for +src: {TP.src(w) == TP.HubPin{n, nv, h, o, s} : TP.Src}
  {git.asks(TP.decide(w)) == [] : List<&2, Up.Ask>}

# LAW: a name the lock resolves to no package, or records no closure for, is
# refused
law hub_pin_unresolved_refused:
  for +w: TW.World
  for +n: String
  for +nv: String
  for +h: String
  for +o: String
  for +s: String
  for src: {TP.src(w) == TP.HubPin{n, nv, h, o, s} : TP.Src}
  for gone: {TP.hub.whole(TP.lock.sects(w), nv, h) == False{} : Bool}
  {TP.refuses(w) == True{} : Bool}

# LAW: the lock it is built with holds the packages of its closure, in order,
# and no others
law hub_lock_is_closure:
  for +ss: List<&2, T.Sect>
  for hs: List<&2, String>
  {P.packs.hashes(TP.hub.packs(ss, hs)) == hs : List<&2, String>}

# LAW: each from the hub
law hub_lock_is_served:
  for +ss: List<&2, T.Sect>
  for hs: List<&2, String>
  {served(TP.hub.packs(ss, hs)) == True{} : Bool}

# LAW: with the files the project's lock records for it
law hub_lock_keeps_files:
  for +ss: List<&2, T.Sect>
  for +hash: String
  for +hs: List<&2, String>
  {TP.hub.packs(ss, hash <> hs)
    == L.Pack{hash, L.Hub{}, L.pack.files(L.pack_of(ss, hash))} <> TP.hub.packs(ss, hs) : List<&2, L.Pack>}

# LAW: a name of the project's lock that names one of them names it there too
law hub_lock_keeps_names:
  for ns: List<&2, L.Name>
  for +hs: List<&2, String>
  for +nv: String
  for held: {L.seen.holds(hs, L.name.find(ns, nv)) == True{} : Bool}
  {L.name.find(TP.hub.names(ns, hs), nv) == L.name.find(ns, nv) : String}

# LAW: and no name of any other package is in it
law hub_lock_names_closure:
  for ns: List<&2, L.Name>
  for +hs: List<&2, String>
  {among(TP.hub.names(ns, hs), hs) == True{} : Bool}
