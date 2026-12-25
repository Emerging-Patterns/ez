# pkg/entry: the file a hub package is taken from. The hub serves a package
# and no word on its entry, so ez picks one: the file asked for, else the
# package's `main.bend`, else its first top-level `.bend` file in manifest
# order, else none. `ez add` records it (laws/AddEntryChosen.bend) and `ez
# lock` finds it for an ask that names no entry (laws/OpenAskResolved.bend).
import Base
import ./pkg.bend as K

# whether a package holds a file at this path
def holds(fs: List<&2, K.Item>, +at: String) -> Bool:
  match fs:
    case []:
      False{}
    case +h <> t:
      +rest = holds(t, at)
      Bool.or(String.eq(K.file.at(h), at), rest)

# a top-level `.bend` file: one with no directory in front of it
def top.one(+at: String) -> Bool:
  Bool.and(String.ends_with(at, ".bend"), Bool.not(String.contains(at, "/")))

# this file when it is a top-level `.bend` file, else the rest's. The rest
# arrives as a thunk, so the first one ends the scan.
def top.at(hit: Bool, +at: String, rest: Unit -> String) -> String:
  match hit:
    case True{}:
      at
    case False{}:
      rest(Unit{})

# the first top-level `.bend` file, in manifest order, "" for none
def top(fs: List<&2, K.Item>) -> String:
  match fs:
    case []:
      ""
    case +h <> t:
      top.at(top.one(K.file.at(h)), K.file.at(h), _u => top(t))

# `main.bend` when the package holds one, else its first top-level file
def main.or(held: Bool, fs: List<&2, K.Item>) -> String:
  match held:
    case True{}:
      "main.bend"
    case False{}:
      top(fs)

# the entry a package is recorded with when none was asked for: its
# `main.bend`, else its first top-level `.bend` file, else none
def of(+fs: List<&2, K.Item>) -> String:
  main.or(holds(fs, "main.bend"), fs)

# the entry asked for, or, when none was, the package's own
def pick(none: Bool, +fs: List<&2, K.Item>, +asked: String) -> String:
  match none:
    case True{}:
      of(fs)
    case False{}:
      asked
