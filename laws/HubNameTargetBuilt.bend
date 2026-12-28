# `ez tool run`, `install` and `upgrade` take a hub package by its
# `<name>@<version>`, as `ez add` does. A target that is one, and that the
# project's ledger does not pin, is built as a project would build it that
# pins that one tool and holds nothing else. The ez.toml of that project is
# one `[tools.*]` section, asking for the package under its own name, from the
# hub the ledger here names or bend's. Its lock is the one `ez lock` makes, so
# the tool is built from the package the hub gives the name and the packages
# that one imports, with git asked nothing (laws/HubToolBuiltFromLock.bend).
#
# The lock is kept in the tool cache, in the directory of that hub and that
# name, so the hub is asked about a name once. It is used again only when it
# pins that package and records everything it is built from, and is made again
# otherwise. No other lock is read: what is kept there is the same whichever
# project asked for it.
#
# A command with nowhere to keep the tool, or to link it, is refused before the
# hub is asked anything, and so is one whose hub could not name a directory of
# the cache. Every other target is what it was: a pin of the project's, a
# repository, or a path (laws/ToolTargetBuildsPin.bend).
#
# also rests on: laws/TargetClassified.bend, laws/HubToolLocked.bend,
# laws/WrittenLedgerReadsBack.bend
import Base
import ../src/pkg/pkg.bend as K
import ../src/toml/toml.bend as T
import ../src/ledger/manifest.bend as M
import ../src/ledger/render.bend as Rend
import ../src/lock/lock.bend as L
import ../src/lock/world.bend as LW
import ../src/ez/target.bend as Tgt
import ../src/tool/world.bend as TW
import ../src/tool/plan.bend as TP
import ../src/tool/named.bend as N
import ./defs/LedgerReadsBackPremise.bend as D1

# whether a command begins as a refusal. Law vocabulary.
def refused(begin: N.Begin) -> Bool:
  match begin:
    case N.Given{}:
      False{}
    case N.Named{_hub, _nv, _at}:
      False{}
    case N.Homeless{_hub, _nv}:
      False{}
    case N.Refused{_why}:
      True{}

# whether a command has nowhere to link what it builds. Law vocabulary.
def linkless(world: TW.World) -> Bool:
  +w = world
  Bool.and(TP.links.act(TW.act(w)), TP.none(TW.bin.of(TW.env(w))))

# LAW: a word the ledger does not pin, that would be a path and that bend
# reads as a hub name, asks for that package
law name_asks_for_package:
  for +w: TW.World
  for +m: M.Manifest
  for +p: String
  for led: {TW.project(w) == M.Good{m} : M.Read}
  for free: {TP.unpinned(m, TW.target(w)) == True{} : Bool}
  for path: {Tgt.classify(TW.target(w)) == Tgt.Local{p} : Tgt.Place}
  for ok: {K.name.ok(TW.target(w)) == True{} : Bool}
  {N.asked(w) == TW.target(w) : String}

# LAW: and the command begins with it, from the project's hub, its lock kept
# in that package's directory of the cache
law name_begins:
  for +w: TW.World
  for +root: String
  for asks: {String.is_empty(N.asked(w)) == False{} : Bool}
  for links: {linkless(w) == False{} : Bool}
  for cache: {TW.cache.of(w) == Some{root} : Maybe<&2, String>}
  for hub: {N.hub.ok(M.hub_of(TW.project(w)), N.asked(w)) == True{} : Bool}
  {N.begin(w) == N.Named{M.hub_of(TW.project(w)), N.asked(w),
    root ++ "/" ++ TP.hub.slug(M.hub_of(TW.project(w)), N.asked(w)) ++ "/ez.lock.toml"} : N.Begin}

# LAW: a word that is no hub name is left as it was given
law other_target_given:
  for +w: TW.World
  for +m: M.Manifest
  for led: {TW.project(w) == M.Good{m} : M.Read}
  for other: {Tgt.aim.named(Tgt.aim(TW.target(w))) == False{} : Bool}
  {N.begin(w) == N.Given{} : N.Begin}

# LAW: and so is one the ledger pins, whatever it names
law pinned_target_given:
  for +w: TW.World
  for +m: M.Manifest
  for led: {TW.project(w) == M.Good{m} : M.Read}
  for pinned: {TP.unpinned(m, TW.target(w)) == False{} : Bool}
  {N.begin(w) == N.Given{} : N.Begin}

# LAW: the ledger it is planned from pins that one tool, from that hub, under
# the package's name, and holds nothing else, whatever lock is beside it
law name_ledger_is_one_tool:
  for +w: TW.World
  for +hub: String
  for +nv: String
  for lock: Maybe<&2, String>
  for +fit: {Rend.renderable(N.model(hub, nv)) == True{} : Bool}
  for rb: D1.ReadsBack(N.model(hub, nv))
  {TW.project(N.world.of(w, hub, nv, lock)) == M.Good{M.Manifest{"", "", "", hub, "", "", [],
    [M.Cli{K.word(String.split(nv, '@'), 0n), "", "", M.Hub{nv}}]}} : M.Read}

# LAW: and all that `ez lock` may tell of what it makes the lock from is that
# ledger: there are no sources, and the lock before it held no name
law name_lock_made_alone:
  for +w: TW.World
  for +hub: String
  for +nv: String
  for +fit: {Rend.renderable(N.model(hub, nv)) == True{} : Bool}
  for rb: D1.ReadsBack(N.model(hub, nv))
  {LW.inputs(N.locking(w, hub, nv)) == LW.Inputs{M.Good{N.model(hub, nv)}, "", LW.Listed{[]},
    [LW.Judged{"ez.lock.toml", LW.Named{[]}}]} : LW.Inputs}

# LAW: a lock that is used is built from as a pin of exactly that package, at
# the hash it gives the name, `body` being the lock's text
law name_builds_package:
  for +w: TW.World
  for +hub: String
  for +nv: String
  for +body: String
  for +fit: {Rend.renderable(N.model(hub, nv)) == True{} : Bool}
  for rb: D1.ReadsBack(N.model(hub, nv))
  for +used: {N.whole(N.world.of(w, hub, nv, Some{body})) == True{} : Bool}
  {TP.src(N.world.of(w, hub, nv, Some{body})) == TP.HubPin{K.word(String.split(nv, '@'), 0n), nv,
    TP.hub.hash(T.sects(T.parse(body)), nv), "",
    TP.hub.slug(L.lock.hub(T.sects(T.parse(body))), nv)} : TP.Src}

# LAW: and one is used only when it records what that package is built from
law used_lock_is_whole:
  for +w: TW.World
  for +n: String
  for +nv: String
  for +h: String
  for +o: String
  for +s: String
  for src: {TP.src(w) == TP.HubPin{n, nv, h, o, s} : TP.Src}
  {N.whole(w) == TP.hub.whole(TP.lock.sects(w), nv, h) : Bool}

# LAW: with nowhere to link it, the command is refused, whatever lock it has
law linkless_name_refused:
  for +w: TW.World
  for +hub: String
  for +nv: String
  for +lock: Maybe<&2, String>
  for links: {linkless(w) == True{} : Bool}
  {TP.refuses(N.world.of(w, hub, nv, lock)) == True{} : Bool}

# LAW: and with nowhere to keep it
law homeless_name_refused:
  for +w: TW.World
  for +hub: String
  for +nv: String
  for +lock: Maybe<&2, String>
  for cache: {TW.cache.of(w) == None{} : Maybe<&2, String>}
  {TP.refuses(N.world.of(w, hub, nv, lock)) == True{} : Bool}

# LAW: and the first does not begin by asking the hub
law linkless_name_asks_nothing:
  for +w: TW.World
  for asks: {String.is_empty(N.asked(w)) == False{} : Bool}
  for links: {linkless(w) == True{} : Bool}
  {N.begin(w) == N.Homeless{M.hub_of(TW.project(w)), N.asked(w)} : N.Begin}

# LAW: nor does the second
law homeless_name_asks_nothing:
  for +w: TW.World
  for asks: {String.is_empty(N.asked(w)) == False{} : Bool}
  for cache: {TW.cache.of(w) == None{} : Maybe<&2, String>}
  {N.begin(w) == N.Homeless{M.hub_of(TW.project(w)), N.asked(w)} : N.Begin}

# LAW: a hub whose directory would leave the cache is refused
law bad_hub_refused:
  for +w: TW.World
  for +root: String
  for asks: {String.is_empty(N.asked(w)) == False{} : Bool}
  for links: {linkless(w) == False{} : Bool}
  for cache: {TW.cache.of(w) == Some{root} : Maybe<&2, String>}
  for bad: {Tgt.slug.ok(TP.hub.slug(M.hub_of(TW.project(w)), N.asked(w))) == False{} : Bool}
  {refused(N.begin(w)) == True{} : Bool}
