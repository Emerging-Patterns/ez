# ws/rounds: what `ez add` goes round on (laws/AddRoundsPlanOnce.bend). The
# add asks for the package first, then the lock after it asks for what it
# reads, a round for each level of the import graph. `add.next`
# (ws/relock.bend) says what to do next from everything answered so far, and
# reads the whole package again wherever it needs its hash, its name or its
# files. The rounds keep what is decided instead: once the package is
# answered, the add is planned, once, and what is left is the lock, which
# goes round on the World that add leaves. Each round takes the step
# `add.next` takes, and the last runs the plan it runs. `ez remove` goes round
# the same way, from the start, since it asks nothing before the lock.
#
# The lock a command goes round on may take packages along with a git
# dependency (lock/along.bend): it begins with those the lock being rewritten
# took (`along`), and goes on with another World once it took one (`onto`).
import Base
import ../lock/plan.bend as LP
import ../lock/world.bend as LW
import ../lock/up.bend as Up
import ../lock/along.bend as Al
import ../relock/relock.bend as R
import ../remove/plan.bend as RP
import ../remove/relock.bend as RR
import ../add/world.bend as A
import ../add/plan.bend as AP
import ../add/hub.bend as H
import ../add/relock.bend as AR
import ../add/moves.bend as Mvs
import ./up.bend as U
import ./relock.bend as Rel

# where an add stands: its package is still asked for, or it ends on a
# refusal, with the World it was read from; or its own half is planned, and
# what is left is the lock after it: the add's own plan, what it moves
# besides, the hash of the package it records, and the lock
type At is Data:
  Open{world: AR.World, next: AR.Next}
  Locking{edit: LP.Plan, moves: List<&2, LP.Effect>, hash: String, lock: Rel.Lock}

# ---------------------------------------------------------------------------
# the lock after the add

# the lock as its rounds begin, which leaves out the files that import no
# package (`U.begin`, laws/PlainLockReadsImporters.bend)
def begun(lk: Rel.Lock) -> Rel.Lock:
  match lk:
    case Rel.Lock{back, world}:
      +bg = U.begin(back, world)
      Rel.Lock{U.begin.back(bg), U.begin.world(bg)}
    case Rel.Stop{why}:
      Rel.Stop{why}

# the lock with more answers in it
def heard(lk: Rel.Lock, rs: List<&2, LW.Reply>) -> Rel.Lock:
  match lk:
    case Rel.Lock{back, world}:
      Rel.Lock{back, LW.more(world, rs, [])}
    case Rel.Stop{why}:
      Rel.Stop{why}

# the World the lock goes round on, none when there is no lock to make
def reads(lk: Rel.Lock) -> Maybe<&2, LW.World>:
  match lk:
    case Rel.Lock{_back, world}:
      Some{world}
    case Rel.Stop{_why}:
      None{}

# the lock, which goes on with this World
def onto(lk: Rel.Lock, world: LW.World) -> Rel.Lock:
  match lk:
    case Rel.Lock{back, _world}:
      Rel.Lock{back, world}
    case Rel.Stop{why}:
      Rel.Stop{why}

# the lock with the packages the one being rewritten took along
def along(lk: Rel.Lock, pool: List<&2, Al.Came>) -> Rel.Lock:
  match lk:
    case Rel.Lock{back, world}:
      Rel.Lock{back, Al.begin(world, pool)}
    case Rel.Stop{why}:
      Rel.Stop{why}

# the lock's plan as it is run from where the add runs
def placed(ws: Rel.Ws, pl: LP.Plan) -> LP.Plan:
  match ws:
    case Rel.Own{}:
      pl
    case Rel.Inside{root}:
      Rel.at.plan(Rel.rooted.at(root), pl)

# the add, what it moves, the note and the lock as one plan
def joined(+ws: Rel.Ws, +edit: LP.Plan, moves: List<&2, LP.Effect>, +hash: String, +lk: Rel.Lock) -> LP.Plan:
  R.join(edit, placed(ws, Rel.lock.plan(lk)), List.append(&2, LP.Effect, moves,
    AR.notes.of(AR.held(Rel.lock.packs(lk), hash), hash)), AR.tail())

# ---------------------------------------------------------------------------
# the add, planned once

# an add that ends on a refusal, which its own plan gives
def ended(pl: LP.Plan, world: AR.World) -> At:
  Open{world, AR.Planned{LP.Plan{[], LP.Refused{LP.why(R.outcome(pl))}}}}

# the lock after an add in a project of its own
def locking.own(did: AR.Did, +aw: A.World, +listing: LW.Listing, locks: List<&2, LW.Reply>) -> At:
  AR.Did{+command, +dep, hash, seeds} = did
  +ss = AR.swaps.of(dep, aw)
  Locking{command, Mvs.writes(ss, listing, dep), hash,
    begun(Rel.Lock{U.Alone{}, R.world(A.here(aw), R.ledger(command, AR.left.of(dep, aw), A.ledger(aw)),
      Mvs.listing(ss, listing), List.append(&2, LW.Reply, seeds, locks))})}

# the lock after an add in a workspace, which is its root's
def locking.root(+root: Rel.Rooted, did: AR.Did, +aw: A.World, locks: List<&2, LW.Reply>) -> At:
  AR.Did{command, +dep, hash, seeds} = did
  +edit = Rel.edit(root, command)
  +was = Rel.ledgers(root, edit, AR.left.of(dep, aw), A.ledger(aw))
  +ch = Rel.add.change.of(root, Rel.add.dep.of(root, dep), aw)
  +now = Rel.spread(was, ch)
  +tn = Rel.add.turned(root, AR.swaps.of(dep, aw), ch, now)
  +ss = Rel.turned.swaps(tn)
  Locking{edit, Rel.add.moves.of(root, was, now, ss, dep), hash,
    begun(Rel.lock.kept(Rel.turned.joined(tn), now, Rel.rooted.moved(root, ss),
      List.append(&2, LW.Reply, seeds, locks)))}

# the lock after an add that decided this
def locking(ws: Rel.Ws, did: AR.Did, world: AR.World) -> At:
  match ws:
    case Rel.Own{}:
      AR.World{+aw, +listing, locks} = world
      locking.own(did, aw, listing, locks)
    case Rel.Inside{+root}:
      AR.World{+aw, _listing, locks} = world
      locking.root(root, did, aw, locks)

# where an add that decided this stands, once it is known whether it refuses
def ready.at(refused: Bool, ws: Rel.Ws, did: AR.Did, world: AR.World) -> At:
  match refused:
    case True{}:
      AR.Did{command, _dep, _hash, _seeds} = did
      ended(command, world)
    case False{}:
      locking(ws, did, world)

# where an add that decided this stands
def ready(ws: Rel.Ws, +did: AR.Did, world: AR.World) -> At:
  AR.Did{command, _dep, _hash, _seeds} = did
  ready.at(R.refuses(command), ws, did, world)

# an add of a git package, by where its World stands before the walk
def settle.git(verdict: AP.Verdict, ws: Rel.Ws, +aw: A.World, world: AR.World) -> At:
  match verdict:
    case AP.Go{}:
      ready(ws, AR.did.git(AP.walked(aw), aw), world)
    case AP.Pending{qs}:
      Open{world, AR.AskGit{AP.asks.of(qs, A.from(aw))}}
    case AP.Stop{why}:
      ended(AP.plan.v(AP.Stop{why}, aw), world)

# an add of a hub package that is still asked for: a round with no question
# brings no answer, so it is refused
def settle.asks(asks: List<&2, LW.Ask>, +aw: A.World, world: AR.World) -> At:
  match asks:
    case []:
      ended(H.plan.v(H.Pending{[]}, aw), world)
    case hd <> tl:
      Open{world, AR.AskHub{hd <> tl}}

# an add of a hub package, by where its World stands
def settle.hub(verdict: H.Verdict, ws: Rel.Ws, +aw: A.World, world: AR.World) -> At:
  match verdict:
    case H.Go{+hash, +fs, ss}:
      ready(ws, AR.did.hub(hash, fs, ss, aw), world)
    case H.Pending{asks}:
      settle.asks(asks, aw, world)
    case H.Stop{why}:
      ended(H.plan.v(H.Stop{why}, aw), world)

# where an add stands, once it is known whether its target is a hub name
def settle.of(named: Bool, ws: Rel.Ws, +aw: A.World, world: AR.World) -> At:
  match named:
    case True{}:
      settle.hub(H.decide(aw), ws, aw, world)
    case False{}:
      settle.git(AP.decide(aw), ws, aw, world)

# where an add stands on its World
def settle(ws: Rel.Ws, +world: AR.World) -> At:
  +aw = AR.add(world)
  settle.of(A.named(aw), ws, aw, world)

# ---------------------------------------------------------------------------
# a round

# the lock's step after an add: its questions, or the whole plan
def round.lock(
  st: LP.Step,
  +ws: Rel.Ws,
  +edit: LP.Plan,
  +moves: List<&2, LP.Effect>,
  +hash: String,
  +lk: Rel.Lock
) -> AR.Next:
  AR.next.asks(R.asks(st), _u => joined(ws, edit, moves, hash, lk))

# what the interpreter does next for an add that stands here
def round(+ws: Rel.Ws, at: At) -> AR.Next:
  match at:
    case Open{_world, next}:
      next
    case Locking{+edit, +moves, +hash, +lk}:
      round.lock(Rel.lock.step(lk), ws, edit, moves, hash, lk)

# where an add stands once git has answered a round of its questions. Only an
# add whose package is still asked for asks git.
def more.git(ws: Rel.Ws, at: At, rs: List<&2, Up.Reply>) -> At:
  match at:
    case Open{world, _next}:
      settle(ws, AR.more(world, rs))
    case Locking{edit, moves, hash, lk}:
      Locking{edit, moves, hash, lk}

# where it stands once the hub has, which only such an add asks
def more.hub(ws: Rel.Ws, at: At, rs: List<&2, LW.Reply>) -> At:
  match at:
    case Open{world, _next}:
      settle(ws, AR.more.hub(world, rs))
    case Locking{edit, moves, hash, lk}:
      Locking{edit, moves, hash, lk}

# where it stands once the lock's questions are answered
def more.lock(at: At, rs: List<&2, LW.Reply>) -> At:
  match at:
    case Open{world, next}:
      Open{world, next}
    case Locking{edit, moves, hash, lk}:
      Locking{edit, moves, hash, heard(lk, rs)}

# the World its lock goes round on, none while its package is asked for
def at.reads(at: At) -> Maybe<&2, LW.World>:
  match at:
    case Open{_world, _next}:
      None{}
    case Locking{_edit, _moves, _hash, lk}:
      reads(lk)

# where it stands once its lock goes on with this World
def at.onto(at: At, world: LW.World) -> At:
  match at:
    case Open{was, next}:
      Open{was, next}
    case Locking{edit, moves, hash, lk}:
      Locking{edit, moves, hash, onto(lk, world)}

# where it stands with the packages the lock being rewritten took along
def at.along(at: At, pool: List<&2, Al.Came>) -> At:
  match at:
    case Open{was, next}:
      Open{was, next}
    case Locking{edit, moves, hash, lk}:
      Locking{edit, moves, hash, along(lk, pool)}

# ---------------------------------------------------------------------------
# `ez remove`

# where a remove stands: it is refused, or its own half is planned, and what
# is left is the lock after it
type Left is Data:
  Refused{plan: LP.Plan}
  Relocking{edit: LP.Plan, lock: Rel.Lock}

# the remove's own plan, as it is run from where it runs
def left.edit(ws: Rel.Ws, rw: RP.World) -> LP.Plan:
  match ws:
    case Rel.Own{}:
      RP.plan(rw)
    case Rel.Inside{+root}:
      Rel.remove.edit(root, rw)

# the lock it makes, wherever it runs
def left.lock(ws: Rel.Ws, +world: RR.World) -> Rel.Lock:
  match ws:
    case Rel.Own{}:
      Rel.Lock{U.Alone{}, RR.lock.world(world)}
    case Rel.Inside{+root}:
      Rel.remove.lock(root, world)

def left.at(refused: Bool, +ws: Rel.Ws, +world: RR.World) -> Left:
  match refused:
    case True{}:
      Refused{Rel.remove.planned(ws, world)}
    case False{}:
      Relocking{left.edit(ws, RR.remove(world)), left.lock(ws, world)}

# where a remove stands on its World
def left(+ws: Rel.Ws, +world: RR.World) -> Left:
  left.at(Rel.remove.stops(ws, RR.remove(world)), ws, world)

# the remove and the lock after it as one plan
def left.joined(ws: Rel.Ws, edit: LP.Plan, lk: Rel.Lock) -> LP.Plan:
  R.join(edit, placed(ws, Rel.lock.plan(lk)), [], RR.tail())

# what the interpreter does next for a remove that stands here
def left.round(+ws: Rel.Ws, at: Left) -> RR.Next:
  match at:
    case Refused{pl}:
      RR.Planned{pl}
    case Relocking{+edit, +lk}:
      RR.next.asks(R.asks(Rel.lock.step(lk)), _u => left.joined(ws, edit, lk))

# where it stands once the lock's questions are answered
def left.more(at: Left, rs: List<&2, LW.Reply>) -> Left:
  match at:
    case Refused{pl}:
      Refused{pl}
    case Relocking{edit, lk}:
      Relocking{edit, heard(lk, rs)}

# the World its lock goes round on, none when it is refused
def left.reads(at: Left) -> Maybe<&2, LW.World>:
  match at:
    case Refused{_plan}:
      None{}
    case Relocking{_edit, lk}:
      reads(lk)

# where it stands once its lock goes on with this World
def left.onto(at: Left, world: LW.World) -> Left:
  match at:
    case Refused{pl}:
      Refused{pl}
    case Relocking{edit, lk}:
      Relocking{edit, onto(lk, world)}

# where it stands with the packages the lock being rewritten took along
def left.along(at: Left, pool: List<&2, Al.Came>) -> Left:
  match at:
    case Refused{pl}:
      Refused{pl}
    case Relocking{edit, lk}:
      Relocking{edit, along(lk, pool)}

# ---------------------------------------------------------------------------
# a round as ez runs it: the same round, taking the lock's plan from the step
# it took rather than planning it again (laws/AddRoundsPlanOnce.bend)

# the plan of a lock that upgrades nothing, taken from the step already taken
# on it
def ran.still(st: LP.Step, lk: Rel.Lock) -> LP.Plan:
  match st:
    case LP.Run{pl}:
      pl
    case LP.Asking{_asks, _ups, _names}:
      Rel.lock.plan(lk)

# the same for any lock
def ran.on(up: Bool, st: LP.Step, lk: Rel.Lock) -> LP.Plan:
  match up:
    case True{}:
      Rel.lock.plan(lk)
    case False{}:
      ran.still(st, lk)

# `Rel.lock.plan`, without planning again what the step on this lock already
# planned (laws/AddRoundsPlanOnce.bend)
def ran.plan(st: LP.Step, +lk: Rel.Lock) -> LP.Plan:
  match lk:
    case Rel.Stop{why}:
      Rel.stop(why)
    case Rel.Lock{+back, +world}:
      ran.on(LW.args.upgrade(world), st, Rel.Lock{back, world})

# `joined`, given the lock's plan
def joined.on(
  +ws: Rel.Ws,
  +edit: LP.Plan,
  moves: List<&2, LP.Effect>,
  +hash: String,
  +lk: Rel.Lock,
  lock: LP.Plan
) -> LP.Plan:
  R.join(edit, placed(ws, lock), List.append(&2, LP.Effect, moves,
    AR.notes.of(AR.held(Rel.lock.packs(lk), hash), hash)), AR.tail())

# `round.lock`, with the plan the step holds
def round.lock.now(
  +st: LP.Step,
  +ws: Rel.Ws,
  +edit: LP.Plan,
  +moves: List<&2, LP.Effect>,
  +hash: String,
  +lk: Rel.Lock
) -> AR.Next:
  AR.next.asks(R.asks(st), _u => joined.on(ws, edit, moves, hash, lk, ran.plan(st, lk)))

# what the interpreter does next for an add that stands here
def round.now(+ws: Rel.Ws, at: At) -> AR.Next:
  match at:
    case Open{_world, next}:
      next
    case Locking{+edit, +moves, +hash, +lk}:
      round.lock.now(Rel.lock.step(lk), ws, edit, moves, hash, lk)

# `left.joined`, given the lock's plan
def left.on(ws: Rel.Ws, edit: LP.Plan, lock: LP.Plan) -> LP.Plan:
  R.join(edit, placed(ws, lock), [], RR.tail())

# the lock's step after a remove, with the plan the step holds
def left.lock.now(+st: LP.Step, ws: Rel.Ws, edit: LP.Plan, +lk: Rel.Lock) -> RR.Next:
  RR.next.asks(R.asks(st), _u => left.on(ws, edit, ran.plan(st, lk)))

# what the interpreter does next for a remove that stands here
def left.round.now(+ws: Rel.Ws, at: Left) -> RR.Next:
  match at:
    case Refused{pl}:
      RR.Planned{pl}
    case Relocking{+edit, +lk}:
      left.lock.now(Rel.lock.step(lk), ws, edit, lk)
