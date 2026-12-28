# proofs of laws/TreeRefusedInPart.bend
import Base
import ../src/check/eq.bend as Eq
import ../src/lock/book.bend as Book
import ../src/ledger/manifest.bend as M
import ../src/toml/toml.bend as T
import ../src/tree/world.bend as TW
import ../src/tree/plan.bend as TP
import ../laws/TreeRefusedInPart.bend as Laws

# LAW: over a view with a file missing, nothing is said
law view_silent:
  for gone: List<&2, String>
  for +view: TP.View
  for lacking: {List.is_empty(&2, String, gone) == False{} : Bool}
  {Laws.silent(TP.step.plan(TP.step.view(gone, view))) == True{} : Bool}

def view_silent(gone, view, lacking):
  match gone view:
    case Nil{} +view:
      Eq.bit.absurd(&2, {Laws.silent(TP.step.plan(TP.step.view([], view))) == True{} : Bool},
        Equal.sym(Bool, True{}, False{}, lacking))
    case Con{_h, _t} TP.View{_n, _ls, _ds, _hs, _gs, _lk, _gr}:
      {==}

# LAW: nor over a ledger, read or not
law read_silent:
  for ledger: M.Read
  for +ss: List<&2, T.Sect>
  for +files: List<&2, TW.Seen>
  for +lacking: {List.is_empty(&2, String, TP.lacks(files)) == False{} : Bool}
  {Laws.silent(TP.step.plan(TP.step.read(ledger, ss, files))) == True{} : Bool}

def read_silent(ledger, ss, files, lacking):
  match ledger:
    case M.Bad{_why}:
      {==}
    case M.Good{+m}:
      view_silent(TP.lacks(files), TP.view.of(m, ss, files), lacking)

# LAW: nor where there is no ez.toml
law ledger_silent:
  for ledger: Maybe<&2, Book.Book>
  for +lock: String
  for +files: List<&2, TW.Seen>
  for +lacking: {List.is_empty(&2, String, TP.lacks(files)) == False{} : Bool}
  {Laws.silent(TP.step.plan(TP.step.ledger(ledger, lock, files))) == True{} : Bool}

def ledger_silent(ledger, lock, files, lacking):
  match ledger:
    case None{}:
      {==}
    case Some{book}:
      read_silent(Book.read(book), T.sects(T.parse(lock)), files, lacking)

# LAW: nor where a workspace's ledgers do not join
law joined_silent:
  for joined: Bool
  for ledger: Maybe<&2, Book.Book>
  for stop: String
  for +lock: String
  for +files: List<&2, TW.Seen>
  for +lacking: {List.is_empty(&2, String, TP.lacks(files)) == False{} : Bool}
  {Laws.silent(TP.step.plan(TP.step.joined(joined, ledger, stop, lock, files))) == True{} : Bool}

def joined_silent(joined, ledger, stop, lock, files, lacking):
  match joined:
    case True{}:
      ledger_silent(ledger, lock, files, lacking)
    case False{}:
      {==}

def Laws.tree_refused_in_part(w, lacking):
  match w:
    case TW.World{+ledger, +stop, +lock, +files}:
      joined_silent(String.is_empty(stop), ledger, stop, lock, files, lacking)
