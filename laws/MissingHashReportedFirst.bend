import Base
import ../src/ledger/manifest.bend as M
import ../src/lock/book.bend as Book

# A dependency with no hash, in ez.toml or in the lock's record of what it
# asks for (laws/AskReadsWithItsPin.bend), is reported by its section's name,
# before any after it, unless it is a workspace member's, which records none.
# A hash is the `0x` name the import line carries, so any other dependency
# without one names a package ez cannot resolve. The ledger does not read, so
# no command goes on with it.

# LAW: a dependency with no pin is the one reported, ahead of those after it
law missing_finds_first:
  for +name: String
  for +entry: String
  for +src: M.Source
  for +tl: List<&2, M.Dep>
  for nm: {Book.is.member(src) == False{} : Bool}
  {Book.open(M.Dep{name, "", entry, src} <> tl) == "deps." ++ name : String}

# LAW: and a ledger with one does not read
law open_refused:
  for +name: String
  for +entry: String
  for +bin: String
  for +hub: String
  for +pubas: String
  for +pubver: String
  for +ds: List<&2, M.Dep>
  for +ts: List<&2, M.Cli>
  for gap: {String.is_empty(Book.open(ds)) == False{} : Bool}
  {Book.settle(M.Manifest{name, entry, bin, hub, pubas, pubver, ds, ts})
    == M.Bad{Book.open(ds) ++ " has no hash, and ez.lock.toml holds none for what it asks"} : M.Read}
