# `ez tree` never prints a tree with a part missing. When a file of a locked
# package is not under BEND_LIB, what that package imports is not known, so
# the command fetches the lock's packages (`TP.step`), and when a file is
# still not there it refuses, with exit 1, and prints no line.
import Base
import ../src/lock/plan.bend as P
import ../src/tree/world.bend as TW
import ../src/tree/plan.bend as TP

# whether a plan refuses and has no effect. Law vocabulary.
def silent(pl: P.Plan) -> Bool:
  match pl:
    case P.Plan{[], P.Refused{_why}}:
      True{}
    case _:
      False{}

# the files a World holds. Law vocabulary.
def files(world: TW.World) -> List<&2, TW.Seen>:
  TW.World{_ledger, _stop, _lock, fs} = world
  fs

# LAW: a World without a file of a locked package has no line printed
law tree_refused_in_part:
  for +w: TW.World
  for lacking: {List.is_empty(&2, String, TP.lacks(files(w))) == False{} : Bool}
  {silent(TP.plan(w)) == True{} : Bool}
