# `ez add` plans its own half once, and goes round on what is left. Once the
# package is answered, what the add decided is kept: its plan, the dependency
# it records, that package's hash, and the World the lock after it reads.
# From then on each round takes the step the add would take from everything
# answered so far, which is what the rest of the laws about `ez add` are
# stated over (`Rel.add.next`): the same questions, and in the end the same
# plan. It holds for a git package and a hub package, in a project of its own
# and in a workspace, whether the add refuses or not, and whatever is
# answered. That the plan it ends on is the command's plan is
# laws/StepRunsThePlan.bend's.
#
# This is internal behavior, not interface. Finding a package's hash, root and
# files is a walk over all of it, and an add that made the walk again wherever
# it needed one of them made it about twenty times. If what is kept fell out
# of step with the World, the add could write a lock for another ledger than
# the one it writes.
import Base
import ../src/lock/world.bend as W
import ../src/lock/plan.bend as LP
import ../src/lock/up.bend as Up
import ../src/pkg/pkg.bend as K
import ../src/add/world.bend as A
import ../src/add/plan.bend as AP
import ../src/add/hub.bend as H
import ../src/add/relock.bend as AR
import ../src/remove/relock.bend as RR
import ../src/ws/relock.bend as Rel
import ../src/ws/rounds.bend as Rd

# LAW: one walk of a git package gives all the add decided: its plan, the
# dependency, the hash and the answers it has for the lock
law one_walk_decides:
  for +aw: A.World
  for +named: {A.named(aw) == False{} : Bool}
  for stands: {AP.decide(aw) == AP.Go{} : AP.Verdict}
  {AR.did(aw) == AR.did.git(AP.walked(aw), aw) : AR.Did}

# LAW: and so does one look at what the hub answered of a hub package
law one_answer_decides:
  for +aw: A.World
  for +hash: String
  for +fs: List<&2, K.Item>
  for +ss: List<&2, String>
  for +named: {A.named(aw) == True{} : Bool}
  for +stands: {H.decide(aw) == H.Go{hash, fs, ss} : H.Verdict}
  {AR.did(aw) == AR.did.hub(hash, fs, ss, aw) : AR.Did}

# LAW: whatever the lock's questions were answered with since the add was
# planned, a round takes the add's step on the World with those answers
law round_is_add_step:
  for +ws: Rel.Ws
  for +world: AR.World
  for +rs: List<&2, W.Reply>
  {Rd.round(ws, Rd.more.lock(Rd.settle(ws, world), rs)) == Rel.add.next(ws, AR.more.lock(world, rs))
    : AR.Next}

# LAW: two rounds of the lock's answers are one round of both
law lock_rounds_add_up:
  for at: Rd.At
  for +xs: List<&2, W.Reply>
  for +ys: List<&2, W.Reply>
  {Rd.more.lock(Rd.more.lock(at, xs), ys) == Rd.more.lock(at, List.append(&2, W.Reply, xs, ys)) : Rd.At}

# LAW: after a round of git's answers, the add stands where it would on the
# World with those answers
law git_round_settles:
  for +ws: Rel.Ws
  for +world: AR.World
  for +asks: List<&2, Up.Ask>
  for +rs: List<&2, Up.Reply>
  for asked: {Rd.round(ws, Rd.settle(ws, world)) == AR.AskGit{asks} : AR.Next}
  {Rd.more.git(ws, Rd.settle(ws, world), rs) == Rd.settle(ws, AR.more(world, rs)) : Rd.At}

# LAW: and so after a round of the hub's
law hub_round_settles:
  for +ws: Rel.Ws
  for +world: AR.World
  for +asks: List<&2, W.Ask>
  for +rs: List<&2, W.Reply>
  for asked: {Rd.round(ws, Rd.settle(ws, world)) == AR.AskHub{asks} : AR.Next}
  {Rd.more.hub(ws, Rd.settle(ws, world), rs) == Rd.settle(ws, AR.more.hub(world, rs)) : Rd.At}

# LAW: the plan a round takes from the step it took is the lock's plan of that
# World, so it is not planned again
law step_plan_is_the_plan:
  for +lk: Rel.Lock
  {Rd.ran.plan(Rel.lock.step(lk), lk) == Rel.lock.plan(lk) : LP.Plan}

# LAW: and the rounds ez runs, which take it, are the rounds
law add_round_as_run:
  for +ws: Rel.Ws
  for at: Rd.At
  {Rd.round.now(ws, at) == Rd.round(ws, at) : AR.Next}

# LAW: a remove's too
law remove_round_as_run:
  for +ws: Rel.Ws
  for at: Rd.Left
  {Rd.left.round.now(ws, at) == Rd.left.round(ws, at) : RR.Next}
