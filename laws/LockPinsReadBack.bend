# ez.toml read beside the lock that was made from it is the ledger the lock
# was made from: the lock's `[deps.*]` and `[tools.*]` tables answer every
# ask that was answered, with the same pin. So a command that follows `ez
# lock` works from the pins `ez lock` settled, and locking again changes
# nothing (laws/LockIdempotent.bend). A lock holds no `vendor`, which says
# what to commit, and no workspace member, whose package is the committed
# tree; both are read from ez.toml.
#
# This is about ez's reader over the lock's tables. That the tables are the
# ledger's pins is laws/LockRecordsItsPins.bend, and that the lock's text
# reads back as its tables is trusted in src/lock/lock.bend. The premise is
# that no name is given two sections, which eztoml refuses in any document
# (eztoml's laws/DefinesEachTableOnce.bend).
import Base
import ../src/toml/toml.bend as T
import ../src/ledger/manifest.bend as M
import ../src/lock/lock.bend as L
import ../src/lock/book.bend as Book
import ./defs/SectionsGivenOnce.bend as D1
import ./defs/WorldAfterLock.bend as D2

# LAW: a ledger that reads, read again beside the lock made from it, reads
# the same
law relocked_reads:
  for +dir: String
  for +text: String
  for +pn: L.Pins
  for +mm: M.Manifest
  for good: {Book.read(Book.Book{text, dir, pn}) == M.Good{mm} : M.Read}
  for once: {D1.once(M.parse(text)) == True{} : Bool}
  {Book.read(Book.Book{text, "", D2.pins.back(M.Good{mm})}) == M.Good{mm} : M.Read}

# LAW: the names and the closures a lock lists ahead of its pins are read as
# no dependency
law names_hold_no_dep:
  for ns: List<&2, L.Name>
  for cs: List<&2, L.Closure>
  for +pn: L.Pins
  {M.deps(D2.tail(ns, cs, pn)) == M.deps(L.pin.sects(pn)) : List<&2, M.Dep>}

# LAW: and as no tool
law names_hold_no_tool:
  for ns: List<&2, L.Name>
  for cs: List<&2, L.Closure>
  for +pn: L.Pins
  {M.tools(D2.tail(ns, cs, pn)) == M.tools(L.pin.sects(pn)) : List<&2, M.Cli>}
