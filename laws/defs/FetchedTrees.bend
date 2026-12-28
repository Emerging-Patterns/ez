# the trees a lock fetched that passed every check, cloned or served by the
# hub. Law vocabulary: ez never calls it.
import Base
import ../../src/lock/lock.bend as L
import ../../src/lock/world.bend as W
import ./LockInputs.bend as D1

# the hash of an answer a clone or the hub gave this lock that passed every
# check: a tree the next plan would lay
def fresh.how(
  how: W.How,
  +orgs: List<&2, L.Origin>,
  +hub: String,
  +hash: String,
  +manifest: String,
  +ss: List<&2, String>
) -> List<&2, String>:
  match how:
    case W.Lib{}:
      []
    case W.Clone{+got}:
      Bool.pick(List<&2, String>,
        D1.passed(W.accept(orgs, hub, hash, W.Got{W.Clone{got}, manifest, ss})), [hash], [])
    case W.Served{+held}:
      Bool.pick(List<&2, String>, held, [], Bool.pick(List<&2, String>,
        D1.passed(W.accept(orgs, hub, hash, W.Got{W.Served{held}, manifest, ss})), [hash], []))

def fresh.one(+orgs: List<&2, L.Origin>, +hub: String, +hash: String, answer: W.Answer) -> List<&2, String>:
  match answer:
    case W.Miss{_why}:
      []
    case W.Got{how, manifest, ss}:
      fresh.how(how, orgs, hub, hash, manifest, ss)
    case W.Said{_text}:
      []
    case W.Locked{_text}:
      []

def fresh.all(+orgs: List<&2, L.Origin>, +hub: String, rs: List<&2, W.Reply>) -> List<&2, String>:
  match rs:
    case []:
      []
    case W.Reply{ask, answer} <> t:
      +hash = W.ask.hash(ask)
      List.append(&2, String, fresh.one(orgs, hub, hash, answer), fresh.all(orgs, hub, t))

# every tree a World's clones and the hub answered that passed every check
def fresh.origins(world: W.World) -> List<&2, String>:
  W.World{+args, +ledger, _listing, replies, +ups} = world
  fresh.all(W.next.origins(W.next(args, ledger, ups)),
    W.next.hub(W.next(args, ledger, ups)), replies)

# and those an upgrade checked out besides, which are all a lock fetched
def fresh.read(world: W.World) -> List<&2, String>:
  W.World{+args, +ledger, _listing, replies, +ups} = world
  +nx = W.next(args, ledger, ups)
  fresh.all(W.next.origins(nx), W.next.hub(nx), W.replies.of(nx, replies))
