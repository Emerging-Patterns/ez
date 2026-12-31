# A dependency a workspace shares (laws/WorkspaceSharesDependencies.bend)
# moves in one place. `ez lock --upgrade` gives each shared entry the pin the
# joint ledger gives its name, writes the root's ledger when an entry
# changed even if no section of it did, leaves the sections that say
# `workspace = true` as they are written, and leaves an entry no ledger takes
# as it was.
#
# `ez add` in such a workspace is planned over the workspace written out, and
# its writes are folded back. A section that took the shared entry and is
# still of its version says `workspace = true` again; a ledger that does not
# change by that is not written; and a plan that would leave a ledger asking
# for another version than the shared one is refused and writes nothing. In a
# project of its own, and in a workspace that shares nothing, the plan is the
# one the add made.
#
# Proved here: each of those decisions. That a folded ledger written out again
# asks for what the plan's asked for, which the planned lock rests on, is
# laws/WorkspaceSharedFoldsBack.bend. Not proved: that the interpreter runs
# the planner over the written-out workspace and then folds (add/run.bend),
# and that the written `[workspace.deps]` text parses back to the entries:
# ez assembles that text, and only eztoml's reading of it says what it holds.
import Base
import ../src/ledger/manifest.bend as M
import ../src/ledger/render.bend as Rend
import ../src/lock/lock.bend as L
import ../src/lock/plan.bend as LP
import ../src/lock/book.bend as Book
import ../src/add/relock.bend as AR
import ../src/ws/shared.bend as Sh
import ../src/ws/up.bend as UUp
import ../src/ws/workspace.bend as W
import ../src/ws/relock.bend as Rel
import ../src/ws/folded.bend as Fold

# LAW: an upgrade gives a shared entry whose name the joint ledger has the
# pin it has there
law upgrade_moves_entry:
  for +filled: M.Dep
  for +js: List<&2, M.Dep>
  for held: {Sh.has(js, M.dep.name(filled)) == True{} : Bool}
  {UUp.shared.back(filled, js) == UUp.dep.back(filled, js) : M.Dep}

# LAW: and one it does not have, which no ledger takes, keeps the pin it had
law upgrade_keeps_unused:
  for +filled: M.Dep
  for +js: List<&2, M.Dep>
  for miss: {Sh.has(js, M.dep.name(filled)) == False{} : Bool}
  {UUp.shared.back(filled, js) == filled : M.Dep}

# LAW: an entry whose pin did not move is written as it was written
law unmoved_entry_as_written:
  for +entry: M.Dep
  for +filled: M.Dep
  for +after: M.Dep
  for same: {String.eq(Rend.dep(after), Rend.dep(filled)) == True{} : Bool}
  {UUp.shared.ask(entry, filled, after) == entry : M.Dep}

# LAW: the root's ledger is written when an entry changed, whatever its
# sections say
law root_written_for_entry:
  for +mm: M.Manifest
  for +joint: M.Manifest
  for +spec: W.Spec
  for +next: W.Spec
  for off: {String.eq(UUp.spec.text(spec), UUp.spec.text(next)) == False{} : Bool}
  {UUp.root.moves(mm, joint, spec, next) == True{} : Bool}

# LAW: a section that takes the shared entry and is still of its version says
# `workspace = true` again: one that took it before, one in the ledger of a
# command that shares, and one under the name that command shares
law section_folds_back:
  for +was: List<&2, M.Dep>
  for +shared: List<&2, M.Dep>
  for +dir: String
  for +own: Bool
  for +key: String
  for +dep: M.Dep
  for hit: {Bool.and(Bool.or(Fold.takes.had(was, M.dep.name(dep)), Bool.or(own, String.eq(M.dep.name(dep), key))),
    Fold.stays(shared, dir, dep)) == True{} : Bool}
  {Fold.fold.dep(was, shared, dir, own, key, dep) == M.Dep{M.dep.name(dep), "", "", M.Member{"", ""}} : M.Dep}

# LAW: and every other section is left as the plan left it
law section_left:
  for +was: List<&2, M.Dep>
  for +shared: List<&2, M.Dep>
  for +dir: String
  for +own: Bool
  for +key: String
  for +dep: M.Dep
  for miss: {Bool.and(Bool.or(Fold.takes.had(was, M.dep.name(dep)), Bool.or(own, String.eq(M.dep.name(dep), key))),
    Fold.stays(shared, dir, dep)) == False{} : Bool}
  {Fold.fold.dep(was, shared, dir, own, key, dep) == dep : M.Dep}

# LAW: a plan folded into a workspace that could not be left so is refused,
# with no effect
law fold_refuses:
  for +why: String
  for +fs: List<&2, Fold.Folded>
  for +run: Fold.Run
  for +es: List<&2, LP.Effect>
  for +names: String
  for +outcome: LP.Outcome
  {Fold.fold.plan(False{}, why, fs, run, es, names, outcome)
    == LP.Plan{[], LP.Refused{why ++ AR.tail()}} : LP.Plan}

# LAW: a plan run in a project of its own is left as it is
law alone_unfolded:
  for +share: Fold.Share
  for +pl: LP.Plan
  {Fold.folded(Rel.Own{}, share, pl) == pl : LP.Plan}

# LAW: and so is one in a workspace that shares nothing, when the command
# shares nothing
law unshared_unfolded:
  for +root: Rel.Rooted
  for +pl: LP.Plan
  for none: {Fold.none(root) == True{} : Bool}
  {Fold.folded(Rel.Inside{root}, Fold.No{}, pl) == pl : LP.Plan}

# LAW: where nothing is shared, the add is planned over the workspace as it is
law unshared_as_it_is:
  for +root: Rel.Rooted
  for none: {Fold.none(root) == True{} : Bool}
  {Fold.plain(Rel.Inside{root}) == Rel.Inside{root} : Rel.Ws}

# LAW: and over its ledger as it is
law unshared_reads_as_it_is:
  for +root: Rel.Rooted
  for led: Maybe<&2, Book.Book>
  for none: {Fold.none(root) == True{} : Bool}
  {Fold.seen(Rel.Inside{root}, led) == led : Maybe<&2, Book.Book>}
