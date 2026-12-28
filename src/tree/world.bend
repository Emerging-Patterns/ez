# tree/world: what `ez tree` reads: ez.toml with the pins of its lock (at a
# workspace root, every member's joined with the root's, as `ez lock` plans
# from), why that could not be made, the lock's text, and the `.bend` files
# of every package the lock records, as BEND_LIB holds them. There is no
# field for the network or for the project's own sources: a dependency is one
# ez.toml names, and what a package imports is in its own files.
#
# The files are asked for by the lock (`Ask`), so they are all known once the
# lock is, and one round of reading answers them.
import Base
import ../lock/book.bend as Book

# a `.bend` file of a locked package: the package's hash, and the file's path
# in it
type Ask is Data:
  Ask{hash: String, at: String}

# that file's text under BEND_LIB, None when it is not there
type Seen is Data:
  Seen{hash: String, text: Maybe<&2, String>}

# everything `ez tree` reads. `stop` is why a workspace's ledgers could not
# be joined, "" when they were or there is no workspace.
type World is Data:
  World{ledger: Maybe<&2, Book.Book>, stop: String, lock: String, files: List<&2, Seen>}

# the lock's path, which is fixed
def lockfile() -> String:
  "ez.lock.toml"
