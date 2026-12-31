# proofs of laws/WorkspaceSharedMoves.bend
import Base
import ../src/ledger/manifest.bend as M
import ../src/ledger/render.bend as Rend
import ../src/check/str.bend as Str
import ../src/lock/plan.bend as LP
import ../src/lock/book.bend as Book
import ../src/ws/shared.bend as Sh
import ../src/ws/up.bend as UUp
import ../src/ws/workspace.bend as W
import ../src/ws/relock.bend as Rel
import ../src/ws/folded.bend as Fold
import ../laws/WorkspaceSharedMoves.bend as Laws

def Laws.upgrade_moves_entry(filled, js, held):
  %Equal.sym(Bool, Sh.has(js, M.dep.name(filled)), True{}, held)
    : {Bool.pick(M.Dep, _, UUp.dep.back(filled, js), filled) == UUp.dep.back(filled, js) : M.Dep}
  {==}

def Laws.upgrade_keeps_unused(filled, js, miss):
  %Equal.sym(Bool, Sh.has(js, M.dep.name(filled)), False{}, miss)
    : {Bool.pick(M.Dep, _, UUp.dep.back(filled, js), filled) == filled : M.Dep}
  {==}

def Laws.unmoved_entry_as_written(entry, filled, after, same):
  %Equal.sym(Bool, String.eq(Rend.dep(after), Rend.dep(filled)), True{}, same)
    : {Sh.ask.after(_, [entry], entry, after) == entry : M.Dep}
  {==}

def Laws.root_written_for_entry(mm, joint, spec, next, off):
  +same = String.eq(Rend.show(mm), Rend.show(UUp.ledger.back(mm, joint)))
  %Equal.sym(Bool, String.eq(UUp.spec.text(spec), UUp.spec.text(next)), False{}, off)
    : {Bool.not(Bool.and(same, _)) == True{} : Bool}
  %Equal.sym(Bool, Bool.and(same, False{}), False{}, Str.and_false(same))
    : {Bool.not(_) == True{} : Bool}
  {==}

def Laws.section_folds_back(was, shared, dir, own, key, dep, hit):
  %Equal.sym(Bool,
    Bool.and(Bool.or(Fold.takes.had(was, M.dep.name(dep)), Bool.or(own, String.eq(M.dep.name(dep), key))),
      Fold.stays(shared, dir, dep)), True{}, hit)
    : {Fold.fold.at(_, dep) == M.Dep{M.dep.name(dep), "", "", M.Member{"", ""}} : M.Dep}
  {==}

def Laws.section_left(was, shared, dir, own, key, dep, miss):
  %Equal.sym(Bool,
    Bool.and(Bool.or(Fold.takes.had(was, M.dep.name(dep)), Bool.or(own, String.eq(M.dep.name(dep), key))),
      Fold.stays(shared, dir, dep)), False{}, miss)
    : {Fold.fold.at(_, dep) == dep : M.Dep}
  {==}

def Laws.fold_refuses(_why, _fs, _run, _es, _names, _outcome):
  {==}

def Laws.alone_unfolded(_share, _pl):
  {==}

def Laws.unshared_unfolded(root, pl, none):
  %Equal.sym(Bool, Fold.none(root), True{}, none)
    : {Fold.fold.root(Bool.and(_, True{}), root, Fold.No{}, pl) == pl : LP.Plan}
  {==}

def Laws.unshared_as_it_is(root, none):
  %Equal.sym(Bool, Fold.none(root), True{}, none)
    : {Rel.Inside{Fold.plain.rooted(_, root)} == Rel.Inside{root} : Rel.Ws}
  {==}

def Laws.unshared_reads_as_it_is(root, led, none):
  %Equal.sym(Bool, Fold.none(root), True{}, none)
    : {Fold.seen.root(_, root, led) == led : Maybe<&2, Book.Book>}
  {==}
