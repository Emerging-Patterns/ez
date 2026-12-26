# proofs of laws/WalkFuelCountsFiles.bend
import Base
import ../src/pkg/pkg.bend as K
import ../laws/WalkFuelCountsFiles.bend as Laws

def Laws.read_counted(got, tree, _at):
  match got:
    case None{}:
      match tree:
        case K.Tree{_whole, _fs, _gone}:
          {==}
    case Some{_text}:
      match tree:
        case K.Tree{_whole, _fs, _gone}:
          {==}
