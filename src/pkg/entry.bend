# pkg/entry: the file a hub package is taken from. The hub serves a package
# and no word on its entry, so ez picks one: the file asked for, else the
# package's own, which laws/HubEntryNamedLikePackage.bend describes. `ez add`
# records it (laws/AddEntryChosen.bend) and `ez lock` finds it for an ask that
# names no entry (laws/OpenAskResolved.bend).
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

# a file that states or proves a package's laws, which nobody imports it for
def gate(+at: String) -> Bool:
  Bool.or(String.eq(at, "LAWS.bend"), String.eq(at, "PROOF.bend"))

# whether a file will do: a top-level `.bend` file, and, when only `code`
# will, not a gate file
def fits(code: Bool, +at: String) -> Bool:
  Bool.and(top.one(at), Bool.not(Bool.and(code, gate(at))))

# this path when it is the one, else the rest's. The rest arrives as a thunk,
# so the first one ends the scan.
def one.of(hit: Bool, +at: String, rest: Unit -> String) -> String:
  match hit:
    case True{}:
      at
    case False{}:
      rest(Unit{})

# the first file that will do, in manifest order, "" for none
def top(+code: Bool, fs: List<&2, K.Item>) -> String:
  match fs:
    case []:
      ""
    case +h <> t:
      one.of(fits(code, K.file.at(h)), K.file.at(h), _u => top(code, t))

# a path that was found, else the rest's
def or.else(+found: String, rest: Unit -> String) -> String:
  one.of(Bool.not(String.is_empty(found)), found, rest)

# the first file that is not a gate file, else the first
def first(+fs: List<&2, K.Item>) -> String:
  or.else(top(True{}, fs), _u => top(False{}, fs))

# the files a list of name pieces may name: all of them joined by dashes, then
# all but the first, down to the last alone
def names.of(ps: List<&2, String>) -> List<&2, String>:
  match ps:
    case []:
      []
    case +h <> +t:
      String.append(String.join(h <> t, "-"), ".bend") <> names.of(t)

# the files a package's name may name: `a-b-c.bend`, `b-c.bend`, `c.bend`
def names(part: String) -> List<&2, String>:
  names.of(String.split(part, '-'))

# the first of some paths that a package holds, "" for none
def first.held(cs: List<&2, String>, +fs: List<&2, K.Item>) -> String:
  match cs:
    case []:
      ""
    case +c <> t:
      one.of(holds(fs, c), c, _u => first.held(t, fs))

# `main.bend` when the package holds one, else the file its name names, else
# its first
def main.or(held: Bool, part: String, +fs: List<&2, K.Item>) -> String:
  match held:
    case True{}:
      "main.bend"
    case False{}:
      or.else(first.held(names(part), fs), _u => first(fs))

# the entry of a package with this name part, when none was asked for
def of(part: String, +fs: List<&2, K.Item>) -> String:
  main.or(holds(fs, "main.bend"), part, fs)

# the entry asked for, or, when none was, the package's own
def pick(none: Bool, part: String, +fs: List<&2, K.Item>, +asked: String) -> String:
  match none:
    case True{}:
      of(part, fs)
    case False{}:
      asked
