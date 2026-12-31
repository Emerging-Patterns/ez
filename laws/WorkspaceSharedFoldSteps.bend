# the steps of folding a plan back, in the order they are taken: the entries
# are brought up to what the plan writes, every ledger of the workspace is
# folded with them, and a ledger that cannot be left so refuses the plan.
import Base
import ../src/ledger/manifest.bend as M
import ../src/lock/plan.bend as LP
import ../src/ws/workspace.bend as W
import ../src/ws/joint.bend as J
import ../src/ws/shared.bend as Sh
import ../src/ws/folded.bend as Fold
import ../src/lock/book.bend as Book

# LAW: the first ledger that cannot be left as folded refuses the whole plan, and none refuses it otherwise
law plan_refused_by_a_ledger:
  for +fs: List<&2, Fold.Folded>
  for +names: String
  for +es: List<&2, LP.Effect>
  for +run: Fold.Run
  for +outcome: LP.Outcome
  {Fold.fold.with(fs, run, es, names, outcome)
    == Fold.fold.plan(String.is_empty(Fold.why(fs)), Fold.why(fs), fs, run, es, names, outcome) : LP.Plan}

# LAW: every ledger is folded with the entries after the plan, and the plan says which moved
law ledgers_folded_with_the_moved:
  for +next: List<&2, M.Dep>
  for +was: List<&2, M.Dep>
  for +spec: W.Spec
  for +bs: List<&2, Fold.Both>
  for +es: List<&2, LP.Effect>
  for +run: Fold.Run
  for +outcome: LP.Outcome
  {Fold.fold.entries(next, was, spec, run, bs, LP.Plan{es, outcome})
    == Fold.fold.with(Fold.fold.all(bs, next, Fold.spec.sharing(spec, next),
        List.is_empty(&2, String, Fold.names.moved(was, next))), run, es,
      String.join(Fold.names.moved(was, next), ", "), outcome) : LP.Plan}

# LAW: the entries are brought up to the plan before any ledger is folded
law entries_brought_up_first:
  for +was: List<&2, M.Dep>
  for +spec: W.Spec
  for +run: Fold.Run
  for +bs: List<&2, Fold.Both>
  for +pl: LP.Plan
  {Fold.fold.over(was, spec, run, bs, pl)
    == Fold.fold.entries(Fold.entries.after(was, run, bs), was, spec, run, bs, pl) : LP.Plan}

# LAW: a plan that succeeds is folded over every ledger of the workspace, beside what it writes there
law every_ledger_folded_over:
  for +spec: W.Spec
  for +book: Book.Book
  for +fs: List<&2, J.Found>
  for +es: List<&2, LP.Effect>
  for +run: Fold.Run
  for +outcome: LP.Outcome
  {Fold.fold.if(False{}, spec, book, fs, run, LP.Plan{es, outcome})
    == Fold.fold.over(W.shared.of(Book.text(book)), spec, run, Fold.both(run, Fold.leds(spec, book, fs), es),
      LP.Plan{es, outcome}) : LP.Plan}
