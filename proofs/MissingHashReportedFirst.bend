# proofs of laws/MissingHashReportedFirst.bend
import Base
import ../src/ledger/manifest.bend as M
import ../src/lock/book.bend as Book
import ../laws/MissingHashReportedFirst.bend as Laws

def Laws.missing_finds_first(name, _entry, src, tl, nm):
  %Equal.sym(Bool, Book.is.member(src), False{}, nm)
    : {Book.open.pick(Bool.or(_, False{}), name, Book.open(tl)) == "deps." ++ name : String}
  {==}

def Laws.open_refused(name, entry, bin, hub, pubas, pubver, ds, ts, gap):
  %Equal.sym(Bool, String.is_empty(Book.open(ds)), False{}, gap)
    : {Book.settle.go(_, Book.open(ds), M.Manifest{name, entry, bin, hub, pubas, pubver, ds, ts})
      == M.Bad{Book.open(ds) ++ " has no hash, and ez.lock.toml holds none for what it asks; run `ez lock`"} : M.Read}
  {==}
