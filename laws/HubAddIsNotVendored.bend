# A hub dependency is never vendored, so `ez add <name>@<version>` lays its
# package under BEND_LIB and never under `.ez/lib`, whatever entry it
# replaces. When that entry is a vendored git dependency, which `--rename`
# can replace (laws/DependencyNameChosen.bend), the plan also removes the tree
# `.ez/lib` holds for it, unless an entry left names it, and its line in
# `.gitignore` goes with the entry.
#
# also rests on: laws/DependencyNameChosen.bend
import Base
import ../src/ledger/manifest.bend as M
import ../src/ledger/render.bend as Rend
import ../src/lock/plan.bend as P
import ../src/lock/world.bend as W
import ../src/add/world.bend as A
import ../src/add/gone.bend as Gone
import ../src/add/hub.bend as H

# whether one effect lays a tree under `.ez/lib`. Law vocabulary.
def commits.one(ef: P.Effect) -> Bool:
  match ef:
    case P.Lay{place, _hash, _files}:
      match place:
        case P.Committed{}:
          True{}
        case _:
          False{}
    case _:
      False{}

# whether any of these does
def commits(es: List<&2, P.Effect>) -> Bool:
  match es:
    case []:
      False{}
    case hd <> tl:
      rest = commits(tl)
      Bool.or(commits.one(hd), rest)

# whether one effect removes the tree of a hash from `.ez/lib`
def removes.one(ef: P.Effect, +hash: String) -> Bool:
  match ef:
    case P.Drop{at}:
      String.eq(at, hash)
    case _:
      False{}

# whether any of these does
def removes(es: List<&2, P.Effect>, +hash: String) -> Bool:
  match es:
    case []:
      False{}
    case hd <> tl:
      rest = removes(tl, hash)
      Bool.or(removes.one(hd, hash), rest)

# LAW: no hub add lays a tree under `.ez/lib`
law hub_add_commits_nothing:
  for +w: A.World
  {commits(P.effects(H.plan(w))) == False{} : Bool}

# LAW: one that replaces a vendored entry removes that entry's tree, when its
# hash names one directory and no entry left has it
law hub_add_removes_replaced_tree:
  for +dep: M.Dep
  for +hash: String
  for +ls: List<&2, W.Source>
  for +m: M.Manifest
  for +w: A.World
  for +old: M.Dep
  for was: {M.find(A.deps.of(m), M.dep.name(dep)) == old : M.Dep}
  for +vend: {M.source.vendor(M.source.dep(old)) == True{} : Bool}
  for +moved: {String.eq(M.dep.hash(old), hash) == False{} : Bool}
  for +safe: {Gone.safe(M.dep.hash(old)) == True{} : Bool}
  for +left: {Gone.holds(A.deps.of(Rend.add.keep(m, dep)), M.dep.hash(old)) == False{} : Bool}
  {removes(H.effects.of(dep, hash, ls, m, w), M.dep.hash(old)) == True{} : Bool}
