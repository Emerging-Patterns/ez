# what a ledger folded back is to declare, beside what the plan's declared
import Base
import ../../src/ledger/manifest.bend as M
import ../../src/pkg/path.bend as P
import ../../src/ws/shared.bend as Sh
import ../../src/ws/joint.bend as J
import ../../src/ws/folded.bend as Fold

# whether no section is read from a shared entry: the ledger is written out,
# as the one a plan leaves is
def written(+shared: List<&2, M.Dep>, ds: List<&2, M.Dep>) -> Bool:
  match ds:
    case []:
      True{}
    case hd <> tl:
      rest = written(shared, tl)
      Bool.and(Bool.not(Sh.takes(shared, hd)), rest)

# whether a repository is the same taken there and back from `dir`
# (laws/PathThereAndBack.bend proves it of a directory of plain names)
def round.src(+dir: String, src: M.Source) -> Bool:
  match src:
    case M.Git{+url, _rev, _tag, _root, _nar, _vend}:
      String.eq(P.anchor(dir, P.back(dir, P.anchor("", url))), P.anchor("", url))
    case _:
      True{}

# whether every shared entry's is
def rounds(+dir: String, ds: List<&2, M.Dep>) -> Bool:
  match ds:
    case []:
      True{}
    case M.Dep{_n, _h, _e, src} <> tl:
      rest = rounds(dir, tl)
      Bool.and(round.src(dir, src), rest)

# whether two lists of sections of the ledger in `dir` ask for the same, one
# for one, as the root reads them
def alike(+dir: String, as: List<&2, M.Dep>, bs: List<&2, M.Dep>) -> Bool:
  match as bs:
    case Nil{} Nil{}:
      True{}
    case Con{a, at} Con{b, bt}:
      rest = alike(dir, at, bt)
      Bool.and(Fold.same.decl(J.dep.at(dir, a), J.dep.at(dir, b)), rest)
    case _ _:
      False{}
