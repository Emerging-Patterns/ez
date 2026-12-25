import Base
import ../src/ledger/manifest.bend as M
import ../src/lock/book.bend as Book

# A dependency with no hash, in ez.toml or in the lock's record of what it
# asks for (laws/AskReadsWithItsPin.bend), is reported by its section's name,
# before any after it, unless it is a workspace member's, which records none.
# A hash is the `0x` name the import line carries, so any other dependency
# without one names a package no command knows the hash of. The ledger does
# not read, so none goes on with it, and the refusal names `ez lock`, which is
# the one that resolves it (laws/OpenAskResolved.bend).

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
    == M.Bad{Book.open(ds) ++ " has no hash, and ez.lock.toml holds none for what it asks; run `ez lock`"} : M.Read}
