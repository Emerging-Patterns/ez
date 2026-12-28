# proofs of laws/TreeWritesNothing.bend
import Base
import ../src/lock/book.bend as Book
import ../src/lock/plan.bend as P
import ../src/ledger/manifest.bend as M
import ../src/toml/toml.bend as T
import ../src/tree/world.bend as TW
import ../src/tree/plan.bend as TP
import ../laws/TreeWritesNothing.bend as Laws

# LAW: the lines of a tree, said, write nothing
law says_quiet:
  for ls: List<&2, String>
  {P.writes.in(TP.says(ls)) == False{} : Bool}

def says_quiet(ls):
  match ls:
    case []:
      {==}
    case _h <> t:
      says_quiet(t)

# LAW: over a view, with a file missing or not
law view_quiet:
  for gone: List<&2, String>
  for +view: TP.View
  {P.writes(TP.step.plan(TP.step.view(gone, view))) == False{} : Bool}

def view_quiet(gone, view):
  match gone view:
    case Nil{} +view:
      says_quiet(TP.view.lines(view))
    case Con{_h, _t} TP.View{_n, _ls, _ds, _hs, _gs, _lk, _gr}:
      {==}

# LAW: over a ledger, read or not
law read_quiet:
  for ledger: M.Read
  for +ss: List<&2, T.Sect>
  for +files: List<&2, TW.Seen>
  {P.writes(TP.step.plan(TP.step.read(ledger, ss, files))) == False{} : Bool}

def read_quiet(ledger, ss, files):
  match ledger:
    case M.Bad{_why}:
      {==}
    case M.Good{+m}:
      view_quiet(TP.lacks(files), TP.view.of(m, ss, files))

# LAW: where there is no ez.toml
law ledger_quiet:
  for ledger: Maybe<&2, Book.Book>
  for +lock: String
  for +files: List<&2, TW.Seen>
  {P.writes(TP.step.plan(TP.step.ledger(ledger, lock, files))) == False{} : Bool}

def ledger_quiet(ledger, lock, files):
  match ledger:
    case None{}:
      {==}
    case Some{book}:
      read_quiet(Book.read(book), T.sects(T.parse(lock)), files)

# LAW: and where a workspace's ledgers do not join
law joined_quiet:
  for joined: Bool
  for ledger: Maybe<&2, Book.Book>
  for stop: String
  for +lock: String
  for +files: List<&2, TW.Seen>
  {P.writes(TP.step.plan(TP.step.joined(joined, ledger, stop, lock, files))) == False{} : Bool}

def joined_quiet(joined, ledger, stop, lock, files):
  match joined:
    case True{}:
      ledger_quiet(ledger, lock, files)
    case False{}:
      {==}

def Laws.tree_writes_nothing(w):
  match w:
    case TW.World{+ledger, +stop, +lock, +files}:
      joined_quiet(String.is_empty(stop), ledger, stop, lock, files)
