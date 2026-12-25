import Base
import ../src/toml/toml.bend as T
import ../src/ledger/manifest.bend as M
import ../src/lock/lock.bend as L
import ../src/lock/book.bend as Book

# LAW: a syntax error is reported before a missing pin, whatever the lock
# holds. A section that did not parse cannot be judged for what it holds.
law problem_syntax_first:
  for +dir: String
  for +bad: String
  for +ss: List<&2, T.Sect>
  for pn: L.Pins
  for e: {False{} == String.is_empty(bad) : Bool}
  {Book.pinned(dir, M.read(bad, ss), pn) == M.Bad{bad} : M.Read}
