# proofs of laws/SyntaxErrorReportedFirst.bend
import Base
import ../src/ledger/manifest.bend as M
import ../src/lock/book.bend as Book
import ../laws/SyntaxErrorReportedFirst.bend as Laws

def Laws.problem_syntax_first(dir, bad, ss, pn, e):
  %e : {Book.pinned(dir, M.read.go(_, bad, ss), pn) == M.Bad{bad} : M.Read}
  {==}
