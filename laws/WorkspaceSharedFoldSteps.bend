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
import ./defs/Folding.bend as D


# LAW: a name both shared and a member's, or else the first ledger that cannot
# be left as folded, refuses the whole plan
law plan_refused_by_a_ledger:
  for +taken: String
  for +fs: List<&2, Fold.Folded>
  for +names: String
  for +es: List<&2, LP.Effect>
  for +run: Fold.Run
  for +outcome: LP.Outcome
  {Fold.fold.with(taken, fs, run, es, names, outcome)
    == Fold.fold.plan(String.is_empty(Sh.first(taken, Fold.why(fs))), Sh.first(taken, Fold.why(fs)), fs, run, es,
      names, outcome) : LP.Plan}

# LAW: every ledger is folded with the entries after the plan, the one the
# command shares among them; a name shared and a member's refuses; the plan
# says which entries are new and which moved, and its lock records no entry no
# ledger has a section for
law ledgers_folded_with_the_moved:
  for +next: List<&2, M.Dep>
  for +was: List<&2, M.Dep>
  for +spec: W.Spec
  for +bs: List<&2, Fold.Both>
  for +key: String
  for +ms: List<&2, J.Member>
  for +es: List<&2, LP.Effect>
  for +run: Fold.Run
  for +outcome: LP.Outcome
  {Fold.fold.entries(next, was, spec, run, bs, key, ms, LP.Plan{es, outcome})
    == Fold.fold.with(J.shared.both(D.after(key, bs, run, next), ms),
      D.ledgers(was, key, spec, run, bs, next),
      run,
      List.append(&2, LP.Effect, Fold.shared.says(Fold.names.new(was, D.after(key, bs, run, next))),
        Fold.fold.locked(es, run, Fold.unlisted.heads(D.after(key, bs, run, next),
          D.ledgers(was, key, spec, run, bs, next)))),
      String.join(Fold.names.moved(was, D.after(key, bs, run, next)), ", "), outcome) : LP.Plan}

# LAW: the entries are brought up to the plan before any ledger is folded, and
# the shared key read off it
law entries_brought_up_first:
  for +was: List<&2, M.Dep>
  for +spec: W.Spec
  for +run: Fold.Run
  for +bs: List<&2, Fold.Both>
  for +share: Fold.Share
  for +ms: List<&2, J.Member>
  for +es: List<&2, LP.Effect>
  for +outcome: LP.Outcome
  {Fold.fold.over(was, spec, run, bs, share, ms, LP.Plan{es, outcome})
    == Fold.fold.entries(Fold.entries.after(was, run, bs), was, spec, run, bs, Fold.shares(share, es, run, bs), ms,
      LP.Plan{es, outcome}) : LP.Plan}

# LAW: a plan that succeeds is folded over every ledger of the workspace,
# beside what it writes there
law every_ledger_folded_over:
  for +spec: W.Spec
  for +book: Book.Book
  for +fs: List<&2, J.Found>
  for +share: Fold.Share
  for +es: List<&2, LP.Effect>
  for +run: Fold.Run
  for +outcome: LP.Outcome
  {Fold.fold.if(False{}, spec, book, fs, run, share, LP.Plan{es, outcome})
    == Fold.fold.over(W.shared.of(Book.text(book)), spec, run, Fold.both(run, Fold.leds(spec, book, fs), es), share,
      J.written(book, fs), LP.Plan{es, outcome}) : LP.Plan}
