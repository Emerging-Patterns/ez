# ws/unserved: what more is said when a hash a committed file imports is one
# the hub does not serve and a workspace member holds the imported files
# (laws/UnservedHashNamesMembers.bend). A member with no published name is
# imported by its hash, which every edit moves, and without the lock of the
# time nothing says which member an older hash was. So no line is rewritten:
# the members that hold every path imported under the hash are named, each with
# what it is now, for whoever wrote the line to choose. Only the reason of a
# refused plan changes. It is pure: lock/run.bend hands it the plan `ez lock`
# is about to run.
import Base
import ../lock/book.bend as Book
import ../lock/lock.bend as L
import ../lock/plan.bend as LP
import ../lock/world.bend as LW
import ../ledger/manifest.bend as M
import ../pkg/path.bend as Path
import ../pkg/pkg.bend as K
import ../pub/plan.bend as PP
import ./joint.bend as J
import ./moved.bend as Mv
import ./up.bend as U
import ./workspace.bend as W

# one import of a package by hash: the file that holds it, the hash and the
# path inside the package
type Line is Data:
  Line{file: String, hash: String, path: String}

# a member as a line could mean it: its `[package] name`, its directory, what
# a line that imports it says now, the directory its package's paths are
# written from and the files of its package
type Cand is Data:
  Cand{name: String, dir: String, now: String, root: String, files: List<&2, String>}

# ---------------------------------------------------------------------------
# the lines

# an import's line, when it names a package by hash
def line.put(+file: String, +spec: String) -> List<&2, Line>:
  Bool.pick(List<&2, Line>, K.is_hub(spec),
    [Line{file, L.spec.hash(spec), String.drop(spec, Nat.add(1n, String.length(L.spec.hash(spec))))}], [])

# the lines of one file's imports
def lines.file(+file: String, specs: List<&2, String>) -> List<&2, Line>:
  match specs:
    case []:
      []
    case hd <> tl:
      List.append(&2, Line, line.put(file, hd), lines.file(file, tl))

# the lines of every file
def lines(fs: List<&2, K.Source>) -> List<&2, Line>:
  match fs:
    case []:
      []
    case K.Source{at, text} <> tl:
      List.append(&2, Line, lines.file(at, K.header(text)), lines(tl))

# the hash the refusal is about: the first imported one it says the hub did
# not serve, "" when it says that of none
def asked.pick(hit: Bool, hash: String, rest: String) -> String:
  match hit:
    case True{}:
      hash
    case False{}:
      rest

# the first of the imported hashes the reason begins by
def asked(ls: List<&2, Line>, +why: String) -> String:
  match ls:
    case []:
      ""
    case Line{_file, +hash, _path} <> tl:
      asked.pick(String.starts_with(why, LW.unnamed(hash)), hash, asked(tl, why))

# whether a text is one of these
def among(xs: List<&2, String>, +one: String) -> Bool:
  match xs:
    case []:
      False{}
    case hd <> tl:
      Bool.or(String.eq(hd, one), among(tl, one))

# a text put in front, unless it is there already
def once.put(there: Bool, x: String, rest: List<&2, String>) -> List<&2, String>:
  match there:
    case True{}:
      rest
    case False{}:
      x <> rest

# the paths imported under a hash, when the line is one of its
def path.put(hit: Bool, path: String, rest: List<&2, String>) -> List<&2, String>:
  match hit:
    case True{}:
      path <> rest
    case False{}:
      rest

# the paths of the lines with a hash
def paths(ls: List<&2, Line>, +hash: String) -> List<&2, String>:
  match ls:
    case []:
      []
    case Line{_file, h, path} <> tl:
      path.put(String.eq(h, hash), path, paths(tl, hash))

# the files that import the hash, each once
def file.put(hit: Bool, +file: String, +rest: List<&2, String>) -> List<&2, String>:
  match hit:
    case True{}:
      once.put(among(rest, file), file, rest)
    case False{}:
      rest

# the files of the lines with a hash
def files(ls: List<&2, Line>, +hash: String) -> List<&2, String>:
  match ls:
    case []:
      []
    case Line{file, h, _path} <> tl:
      file.put(String.eq(h, hash), file, files(tl, hash))

# ---------------------------------------------------------------------------
# the members a line can mean

# whether a package has a file at every path
def holds(+files: List<&2, String>, paths: List<&2, String>) -> Bool:
  match paths:
    case []:
      True{}
    case hd <> tl:
      Bool.and(among(files, hd), holds(files, tl))

# where a package's files are in the project
def homes(+root: String, files: List<&2, String>) -> List<&2, String>:
  match files:
    case []:
      []
    case hd <> tl:
      Path.join(root, hd) <> homes(root, tl)

# whether one of the files that import the hash is a file of the package, whose
# hash would then hold itself
def itself(+root: String, +files: List<&2, String>, by: List<&2, String>) -> Bool:
  match by:
    case []:
      False{}
    case hd <> tl:
      Bool.or(among(homes(root, files), hd), itself(root, files, tl))

# a member that holds them, in front
def named.put(hit: Bool, cand: Cand, rest: List<&2, Cand>) -> List<&2, Cand>:
  match hit:
    case True{}:
      cand <> rest
    case False{}:
      rest

# the members that have a file at every imported path and hold none of the
# files `by` that import them
def named(cs: List<&2, Cand>, +paths: List<&2, String>, +by: List<&2, String>) -> List<&2, Cand>:
  match cs:
    case []:
      []
    case +hd <> tl:
      Cand{_name, _dir, _now, root, +fs} = hd
      named.put(Bool.and(holds(fs, paths), Bool.not(itself(root, fs, by))), hd, named(tl, paths, by))

# ---------------------------------------------------------------------------
# the members

# the paths a package lays its files at
def items(sums: List<&2, K.Item>) -> List<&2, String>:
  match sums:
    case []:
      []
    case K.Item{at, _sum} <> tl:
      at <> items(tl)

# what a line that imports a member says: its published name, or its hash
def now.of(named: PP.Named, hash: String) -> List<&2, String>:
  match named:
    case PP.ByHash{}:
      [hash]
    case PP.ByName{nv}:
      [nv]
    case PP.Unnamed{_why}:
      []

# a member with its package walked, none when it has none or no way to be
# imported
def cand.now(
  now: List<&2, String>,
  name: String,
  dir: String,
  root: String,
  files: List<&2, String>
) -> List<&2, Cand>:
  match now:
    case []:
      []
    case hd <> _tl:
      [Cand{name, dir, hd, root, files}]

def cand.walked(got: K.Walked, named: PP.Named, name: String, dir: String) -> List<&2, Cand>:
  match got:
    case K.Walked{hash, root, _fs, sums}:
      cand.now(now.of(named, hash), name, dir, root, items(sums))
    case K.Asks{_at}:
      []
    case K.Refused{_why}:
      []

# one member as a line could mean it
def cand(mb: J.Member, +tree: List<&2, K.Source>) -> List<&2, Cand>:
  J.Member{+dir, mm} = mb
  M.Manifest{name, entry, _b, _h, pa, pv, _ds, _ts} = mm
  cand.walked(K.of(J.entry.at(dir, entry), tree), PP.naming(pa, pv), name, W.segs.text(dir))

# every member of the workspace a line can mean
def cands(ms: List<&2, J.Member>, +tree: List<&2, K.Source>) -> List<&2, Cand>:
  match ms:
    case []:
      []
    case hd <> tl:
      List.append(&2, Cand, cand(hd, tree), cands(tl, tree))

# ---------------------------------------------------------------------------
# what is said

# one member, as it is named
def shown(cand: Cand) -> String:
  Cand{name, dir, now, _root, _files} = cand
  "\n  " ++ name ++ " (" ++ M.root.or(dir) ++ ") is " ++ now

# every one
def shown.all(cs: List<&2, Cand>) -> String:
  match cs:
    case []:
      ""
    case hd <> tl:
      shown(hd) ++ shown.all(tl)

# what follows the reason: nothing when no member can be meant
def more(cs: List<&2, Cand>, +hash: String, +by: List<&2, String>) -> String:
  match cs:
    case []:
      ""
    case hd <> tl:
      "\nIt may also be a workspace member as it was before an edit, which ez has no record of. " ++
        "The members with every file " ++ String.join(by, ", ") ++ " imports from it:" ++ shown.all(hd <> tl) ++
        "\nIf you meant one of these, write what it is now in place of " ++ hash ++ " and run `ez lock`."

# a refused plan's reason with that behind it; its effects are as they were
def told(pl: LP.Plan, +text: String) -> LP.Plan:
  LP.Plan{es, outcome} = pl
  match outcome:
    case LP.Success{}:
      LP.Plan{es, LP.Success{}}
    case LP.Refused{why}:
      LP.Plan{es, LP.Refused{why ++ text}}

# the reason a plan refuses with, "" when it goes through
def why.of(pl: LP.Plan) -> String:
  LP.Plan{_es, outcome} = pl
  match outcome:
    case LP.Success{}:
      ""
    case LP.Refused{why}:
      why

# what is said of a hash, `ls` every line and `cs` every member
def about(+ls: List<&2, Line>, +cs: List<&2, Cand>, +hash: String) -> String:
  +by = files(ls, hash)
  more(named(cs, paths(ls, hash), by), hash, by)

# the project's own committed files
def own(listing: LW.Listing) -> List<&2, K.Source>:
  Mv.own(J.files(listing))

# nothing to add when the reason is of no imported hash, and no member is
# walked
def hinted.at(
  none: Bool,
  ls: List<&2, Line>,
  ms: List<&2, J.Member>,
  tree: List<&2, K.Source>,
  hash: String,
  pl: LP.Plan
) -> LP.Plan:
  match none:
    case True{}:
      pl
    case False{}:
      told(pl, about(ls, cands(ms, tree), hash))

# the plan with the members an unserved hash can be, `files` the committed ones
def hinted.files(+book: Book.Book, +fs: List<&2, J.Found>, +files: List<&2, K.Source>, +pl: LP.Plan) -> LP.Plan:
  +ls = lines(files)
  +hash = asked(ls, why.of(pl))
  hinted.at(String.is_empty(hash), ls, J.written(book, fs), J.tree(fs, files), hash, pl)

# whether a reason can be one about a hash the hub does not serve, as far as
# its text says (`LW.unnamed`, a hash beginning `0x`)
def worth(why: String) -> Bool:
  String.starts_with(why, "ez: 0x")

# by that: the plan as it is, with nothing of the workspace read, or judged
def hinted.when(look: Bool, back: U.Back, listing: LW.Listing, pl: LP.Plan) -> LP.Plan:
  match look:
    case False{}:
      pl
    case True{}:
      match back:
        case U.Alone{}:
          pl
        case U.Back{book, _spec, fs, _lock}:
          hinted.files(book, fs, own(listing), pl)

# the plan `ez lock` runs, at a workspace root `back` and as `git ls-files`
# listed it when the command began
def hinted(back: U.Back, listing: LW.Listing, +pl: LP.Plan) -> LP.Plan:
  hinted.when(worth(why.of(pl)), back, listing, pl)
