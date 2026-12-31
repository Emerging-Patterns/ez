# proofs of laws/WorkspaceRemoveRefusalWritesNothing.bend
import Base
import ../src/lock/plan.bend as P
import ../src/relock/relock.bend as R
import ../src/remove/relock.bend as RR
import ../src/ws/relock.bend as Rel
import ../laws/WorkspaceRemoveRefusalWritesNothing.bend as Laws
import ./lemmas/JoinedPlanRefusals.bend as M1

# the same for the plan `ez remove` makes, with which files it reports given
# as `still`
law unless_quiet:
  for still: List<&2, String>
  for +e: P.Plan
  for l: P.Plan
  for r: {R.refuses(Rel.remove.unless(still, R.join(e, l, [], RR.tail()))) == True{} : Bool}
  {P.writes(Rel.remove.unless(still, R.join(e, l, [], RR.tail()))) == False{} : Bool}

def unless_quiet(still, e, l, r):
  match still:
    case []:
      M1.join_quiet(e, l, [], RR.tail(), r)
    case _hd <> _tl:
      {==}

def Laws.remove_ws_refusal_writes_nothing(root, w, rf):
  match w:
    case RR.World{+r, +here, +listing, +locks}:
      unless_quiet(Rel.remove.still(root, r), Rel.remove.edit(root, r),
        Rel.at.plan(Rel.rooted.at(root), Rel.lock.plan(Rel.remove.lock(root, RR.World{r, here, listing, locks}))), rf)
