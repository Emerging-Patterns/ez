# tool/named: a tool asked for by a hub package's `<name>@<version>`, which
# the project does not pin (laws/HubNameTargetBuilt.bend). It is built as a
# project that pins that one tool and holds nothing else would build it: the
# ledger of that project is made here, its lock is the one `ez lock` makes of
# it, and from there the target is a pin like any other, planned by
# tool/plan.bend. The lock is kept in the tool cache beside the tool's
# binaries, so the hub is asked about a name once. A name on the hub is one
# package for good, and the lock says which, so a kept lock does not go stale.
#
# Which hub is the project's to say, as it is for every name in the project;
# nothing else of the project's is read. Its own lock is not, so what is kept
# in the cache is the same whichever project asked first.
import Base
import ./world.bend as TW
import ./plan.bend as TP
import ../ez/target.bend as Tgt
import ../ledger/manifest.bend as M
import ../ledger/render.bend as Rend
import ../lock/book.bend as Book
import ../lock/world.bend as LW
import ../relock/relock.bend as Relock
import ../pkg/pkg.bend as K
import ../toml/toml.bend as T

# the hub package a target names, "" when it names none
def named.of(aim: Tgt.Aim) -> String:
  match aim:
    case Tgt.Named{nv}:
      nv
    case Tgt.Placed{_place}:
      ""

# a target the project pins is that pin, whatever else its word could name
def asked.free(free: Bool, +target: String) -> String:
  match free:
    case True{}:
      named.of(Tgt.aim(target))
    case False{}:
      ""

# the hub package a target asks for, "" when it asks for none or the project's
# ledger does not parse, which the planner refuses
def asked.read(led: M.Read, +target: String) -> String:
  match led:
    case M.Bad{_why}:
      ""
    case M.Good{+m}:
      asked.free(TP.unpinned(m, target), target)

# the hub package the command's target asks for, "" for none
def asked(+world: TW.World) -> String:
  asked.read(TW.project(world), TW.target(world))

# the tool's name: the package's, without its version
def name.of(+nv: String) -> String:
  K.word(String.split(nv, '@'), 0n)

# the project it is built as: the tool, from this hub, and nothing else
def model(+hub: String, +nv: String) -> M.Manifest:
  M.Manifest{"", "", "", hub, "", "", [], [M.Cli{name.of(nv), "", "", M.Hub{nv}}]}

# that project's ez.toml
def toml(+hub: String, +nv: String) -> String:
  Rend.show(model(hub, nv))

# where its lock is kept: in the tool's own directory of the cache
def lock.at(+root: String, +hub: String, +nv: String) -> String:
  root ++ "/" ++ TP.hub.slug(hub, nv) ++ "/ez.lock.toml"

# the World the tool is planned from: this command's, in the project it is
# built as, with the lock that project has
def world.of(world: TW.World, +hub: String, +nv: String, +lock: Maybe<&2, String>) -> TW.World:
  TW.World{act, _t, want, here, env, bend, _project, _lock, _rs, _ups} = world
  TW.start(act, name.of(nv), want, here, env, bend, Some{toml(hub, nv)}, lock)

# the World `ez lock` plans that project's lock on. It has no sources, and it
# had no lock before, whatever ez.lock.toml is in the directory ez runs in.
def locking(world: TW.World, +hub: String, +nv: String) -> LW.World:
  Relock.world(TW.here(world), Some{Book.alone(toml(hub, nv))}, LW.Listed{[]}, [LW.Reply{LW.Lock{}, LW.Locked{""}}])

# whether a lock that was kept is one the tool can be built from: it pins the
# package asked for, and records what that is built from. One that is not
# there, or was cut short, is not, and is made again.
def whole.src(found: TP.Src, +ss: List<&2, T.Sect>) -> Bool:
  match found:
    case TP.HubPin{_n, +nv, +h, _o, _s}:
      TP.hub.whole(ss, nv, h)
    case TP.Pin{_n, _u, _r, _o}:
      False{}
    case TP.Free{_pl}:
      False{}
    case TP.NoSrc{_why}:
      False{}

# whether the lock in this World is
def whole(+world: TW.World) -> Bool:
  whole.src(TP.src(world), TP.lock.sects(world))

# how a tool command begins: with the target as it was given; with a hub
# package, from this hub, whose lock is kept here; with one that has nowhere
# to be kept or linked, which the planner refuses before anything is asked; or
# refused, for a hub whose URL no ledger can hold or no cache can be named by
type Begin is Data:
  Given{}
  Named{hub: String, nv: String, at: String}
  Homeless{hub: String, nv: String}
  Refused{why: String}

def begin.hub(ok: Bool, +root: String, +hub: String, +nv: String) -> Begin:
  match ok:
    case True{}:
      Named{hub, nv, lock.at(root, hub, nv)}
    case False{}:
      Refused{"ez: the hub in ez.toml, " ++ hub ++ ", is not a URL ez can use"}

# whether a hub can be written in a ledger and names a directory of the cache
def hub.ok(+hub: String, +nv: String) -> Bool:
  Bool.and(Rend.renderable(model(hub, nv)), Tgt.slug.ok(TP.hub.slug(hub, nv)))

def begin.root(got: Maybe<&2, String>, +hub: String, +nv: String) -> Begin:
  match got:
    case None{}:
      Homeless{hub, nv}
    case Some{+root}:
      begin.hub(hub.ok(hub, nv), root, hub, nv)

def begin.bin(nowhere: Bool, root: Maybe<&2, String>, +hub: String, +nv: String) -> Begin:
  match nowhere:
    case True{}:
      Homeless{hub, nv}
    case False{}:
      begin.root(root, hub, nv)

def begin.at(none: Bool, +nv: String, +world: TW.World) -> Begin:
  match none:
    case True{}:
      Given{}
    case False{}:
      begin.bin(Bool.and(TP.links.act(TW.act(world)), TP.none(TW.bin.of(TW.env(world)))),
        TW.cache.of(world), M.hub_of(TW.project(world)), nv)

# how a tool command begins
def begin(+world: TW.World) -> Begin:
  begin.at(String.is_empty(asked(world)), asked(world), world)
