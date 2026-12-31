# `ez remove` of a shared dependency.
#
# In a package it takes the package's section and leaves the root's entry
# while another ledger takes it. When the plan leaves no ledger taking it, the
# same plan takes the entry out of the root's ledger and says so. At the root,
# for a name the root has no section for, the entry is taken out when no
# ledger takes it, and otherwise the remove is refused, writes nothing and
# names the ledgers. In a project of its own, for a name that is not shared,
# and where the remove is refused anyway, the plan is the one the remove made.
#
# Proved here: each of those decisions. Not proved: that the interpreter asks
# them (remove/run.bend).
import Base
import ../src/ledger/manifest.bend as M
import ../src/lock/plan.bend as LP
import ../src/lock/book.bend as Book
import ../src/add/relock.bend as AR
import ../src/ws/workspace.bend as W
import ../src/ws/joint.bend as J
import ../src/ws/shared.bend as Sh
import ../src/ws/relock.bend as Rel
import ../src/ws/folded.bend as Fold
import ../src/lock/world.bend as WW
import ../src/ws/up.bend as UUp
import ./defs/RootWrote.bend as D

# LAW: a remove in a project of its own is left as it is
law remove_alone:
  for +name: String
  for +pl: LP.Plan
  {Fold.removed(Rel.Own{}, name, pl) == pl : LP.Plan}

# LAW: and so is one of a name that is not shared
law remove_unshared:
  for +name: String
  for +spec: W.Spec
  for +book: Book.Book
  for +fs: List<&2, J.Found>
  for +run: Fold.Run
  for +pl: LP.Plan
  {Fold.removed.shared(False{}, name, spec, book, fs, run, pl) == pl : LP.Plan}

# LAW: a remove that is refused stays as it was refused
law refused_remove_kept:
  for +name: String
  for +spec: W.Spec
  for +book: Book.Book
  for +fs: List<&2, J.Found>
  for +run: Fold.Run
  for +es: List<&2, LP.Effect>
  for +outcome: LP.Outcome
  {Fold.removed.if(True{}, name, spec, book, fs, run, es, outcome) == LP.Plan{es, outcome} : LP.Plan}

# LAW: the entry stays while a ledger takes it
law taken_entry_stays:
  for +name: String
  for +spec: W.Spec
  for +book: Book.Book
  for +run: Fold.Run
  for +es: List<&2, LP.Effect>
  for +outcome: LP.Outcome
  {Fold.removed.last(True{}, name, spec, book, run, es, outcome) == LP.Plan{es, outcome} : LP.Plan}

# LAW: and a ledger takes it exactly when one of them, as the plan leaves it,
# does
law taken_by_any:
  for +bk: Book.Book
  for +dir: String
  for +wr: Fold.Wrote
  for +tl: List<&2, Fold.Both>
  for +name: String
  {Fold.taken.by(Fold.Both{dir, bk, wr} <> tl, name)
    == Bool.or(J.takes(Fold.deps(Fold.written.or(wr, Book.text(bk))), name), Fold.taken.by(tl, name)) : Bool}

# LAW: the entry taken out is no longer among those shared
law entry_gone:
  for +ds: List<&2, M.Dep>
  for +name: String
  {Sh.has(Fold.entries.without(ds, name), name) == False{} : Bool}

# LAW: and every other entry stays
law other_entries_stay:
  for +hd: M.Dep
  for +tl: List<&2, M.Dep>
  for +name: String
  for other: {String.eq(M.dep.name(hd), name) == False{} : Bool}
  {Fold.entries.without(hd <> tl, name) == hd <> Fold.entries.without(tl, name) : List<&2, M.Dep>}

# LAW: at the root, a shared name some ledger takes is refused and nothing is
# written
law root_remove_refused:
  for +users: List<&2, String>
  for +name: String
  for +spec: W.Spec
  for +book: Book.Book
  {Fold.removed.entry(False{}, users, name, spec, book)
    == LP.Plan{[], LP.Refused{Fold.still.taken(name, users)}} : LP.Plan}

# LAW: that refusal says the name is shared and lists the ledgers that take it,
# whether there is one or more
law still_taken_named:
  for +name: String
  for +users: List<&2, String>
  {Fold.still.taken(name, users)
    == String.append("ez: ", String.append(name, String.append(" is shared by the workspace and taken by ",
      String.append(String.join(users, ", "), "; remove it there first")))) : String}

# LAW: every effect of a remove is looked at, in its place
law every_write_rewritten:
  for +e: LP.Effect
  for +tl: List<&2, LP.Effect>
  for +a: String
  for +b: String
  for +text: String
  {Fold.rewrite(e <> tl, a, b, text) == Fold.rewrite.one(e, a, b, text, Fold.rewrite(tl, a, b, text))
    : List<&2, LP.Effect>}

# LAW: a package laid stays
law lay_stays:
  for +pl: LP.Place
  for +hash: String
  for +files: List<&2, WW.Source>
  for +a: String
  for +b: String
  for +text: String
  for +rest: List<&2, LP.Effect>
  {Fold.rewrite.one(LP.Lay{pl, hash, files}, a, b, text, rest) == LP.Lay{pl, hash, files} <> rest : List<&2, LP.Effect>}

# LAW: a package dropped stays
law drop_stays:
  for +hash: String
  for +a: String
  for +b: String
  for +text: String
  for +rest: List<&2, LP.Effect>
  {Fold.rewrite.one(LP.Drop{hash}, a, b, text, rest) == LP.Drop{hash} <> rest : List<&2, LP.Effect>}

# LAW: a line said stays
law said_stays:
  for +line: String
  for +a: String
  for +b: String
  for +text: String
  for +rest: List<&2, LP.Effect>
  {Fold.rewrite.one(LP.Say{line}, a, b, text, rest) == LP.Say{line} <> rest : List<&2, LP.Effect>}

# LAW: a name recorded stays
law recorded_stays:
  for +nv: String
  for +hash: String
  for +a: String
  for +b: String
  for +text: String
  for +rest: List<&2, LP.Effect>
  {Fold.rewrite.one(LP.Name{nv, hash}, a, b, text, rest) == LP.Name{nv, hash} <> rest : List<&2, LP.Effect>}

# LAW: a write of the root's ledger takes the text without the entry, and another keeps its own
law root_write_replaced:
  for +path: String
  for +was: String
  for +a: String
  for +b: String
  for +text: String
  for +rest: List<&2, LP.Effect>
  {Fold.rewrite.one(LP.Write{path, was}, a, b, text, rest)
    == Fold.write.choose(Bool.or(String.eq(path, a), String.eq(path, b)), LP.Write{path, text} <> rest,
      LP.Write{path, was} <> rest) : List<&2, LP.Effect>}

# LAW: a plan that writes the root's ledger has that write rewritten
law root_write_placed:
  for +es: List<&2, LP.Effect>
  for +a: String
  for +b: String
  for +text: String
  {Fold.place(True{}, es, a, b, text) == Fold.rewrite(es, a, b, text) : List<&2, LP.Effect>}

# LAW: and one that does not is given it
law root_write_added:
  for +es: List<&2, LP.Effect>
  for +a: String
  for +b: String
  for +text: String
  {Fold.place(False{}, es, a, b, text) == LP.Write{a, text} <> es : List<&2, LP.Effect>}

# LAW: the `[workspace]` table written then shares every entry but that one
law table_without_entry:
  for +es: List<&2, W.Entry>
  for +ex: List<&2, List<&2, String>>
  for +sh: List<&2, M.Dep>
  for +name: String
  {Fold.spec.without(W.Spec{es, ex, sh}, name) == W.Spec{es, ex, Fold.entries.without(sh, name)} : W.Spec}

# LAW: and the root's ledger is written with that table
law root_text_without_entry:
  for +mm: M.Manifest
  for +spec: W.Spec
  for +old: String
  for +text: String
  {Fold.without.text(M.Good{mm}, spec, old, text) == UUp.root.text(mm, spec, W.root.of(old)) : String}

# LAW: when no ledger takes the entry after the remove, the plan writes the root without it and says so
law entry_goes_with_the_plan:
  for +name: String
  for +spec: W.Spec
  for +book: Book.Book
  for +run: Fold.Run
  for +es: List<&2, LP.Effect>
  for +outcome: LP.Outcome
  {Fold.removed.last(False{}, name, spec, book, run, es, outcome)
    == LP.Plan{List.append(&2, LP.Effect, Fold.place(Fold.removed.wrote(D.root(run, es)), es, Fold.seat(run, ""),
        Fold.seat.own(Fold.here(run, ""), Fold.seat(run, "")),
        Fold.without.text(M.parse(Fold.written.or(D.root(run, es), Book.text(book))), Fold.spec.without(spec, name),
          Book.text(book), Fold.written.or(D.root(run, es), Book.text(book)))),
      [LP.Say{Fold.unshared(name)}]), outcome} : LP.Plan}
