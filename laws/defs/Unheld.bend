# a path no ledger is written at
import Base
import ../../src/ws/folded.bend as Fold

# whether no ledger of a list is written at a path, from where the command runs
def unheld(fs: List<&2, Fold.Folded>, +run: Fold.Run, +path: String) -> Bool:
  match fs:
    case []:
      True{}
    case Fold.Folded{dir, _m, _t, _w} <> tl:
      rest = unheld(tl, run, path)
      Bool.and(Bool.not(Fold.hit(run, dir, path)), rest)
