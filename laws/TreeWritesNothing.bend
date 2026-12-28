# `ez tree` writes nothing in the project. Its plan is lines said and how the
# command ends. The packages it fetches when BEND_LIB lacks one are laid by
# `ez fetch`, as laws/FetchLaysTheLock.bend says.
import Base
import ../src/lock/plan.bend as P
import ../src/tree/world.bend as TW
import ../src/tree/plan.bend as TP

# LAW: whatever `ez tree` finds, its plan writes, lays and removes nothing
law tree_writes_nothing:
  for w: TW.World
  {P.writes(TP.plan(w)) == False{} : Bool}
