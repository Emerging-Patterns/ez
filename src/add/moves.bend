# add/moves: what `ez add` moves with a dependency
# (laws/AddMovesImports.bend). An add of a package the ledger already records
# at another version replaces its entry, so an import line that names the old
# one names a package the ledger no longer records. The add rewrites those
# lines as `ez lock --upgrade` rewrites a moved git dependency's
# (`U.reimport.many`, ledger/upgrade.bend), in the `.bend` files git lists,
# which are the files the lock after the add reads. A line names a package by
# its `0x` hash or, for a hub package, by its `<name>@<version>`, so an add
# makes up to two moves. Everything here is pure: add/relock.bend and
# ws/relock.bend plan with it.
import Base
import ../lock/plan.bend as P
import ../lock/world.bend as W
import ../ledger/manifest.bend as M
import ../ledger/upgrade.bend as U

# ---------------------------------------------------------------------------
# what moves

# whether an import has to stop naming `old`: it names something, and the new
# one is another
def moved(+old: String, +new: String) -> Bool:
  Bool.and(Bool.not(String.is_empty(old)), Bool.not(String.eq(old, new)))

# a move in front of the rest, when it is one
def put(hit: Bool, old: String, new: String, rest: List<&2, U.Swap>) -> List<&2, U.Swap>:
  match hit:
    case True{}:
      U.Swap{old, new} <> rest
    case False{}:
      rest

# the `<name>@<version>` an import may name a source by, "" for none
def named(src: M.Source) -> String:
  match src:
    case M.Hub{nv}:
      nv
    case M.Git{_url, _rev, _tag, _root, _nar, _vend}:
      ""
    case M.Member{_path, _nv}:
      ""

# how an import names a dependency: by its name when it has one, else by its
# hash
def spelled(+dep: M.Dep) -> String:
  +nv = named(M.source.dep(dep))
  Bool.pick(String, String.is_empty(nv), M.dep.hash(dep), nv)

# the moves an entry replaced by another makes: its hash to the new hash, and
# its name to how an import names the new one. A source with no name is only
# imported by its hash, so that moves to how an import names the new one too:
# a git dependency replaced by a hub package leaves lines that name the hub's.
def of(+old: M.Dep, +new: M.Dep) -> List<&2, U.Swap>:
  +oh = M.dep.hash(old)
  +on = named(M.source.dep(old))
  +nn = spelled(new)
  +nh = Bool.pick(String, String.is_empty(on), nn, M.dep.hash(new))
  put(moved(oh, nh), oh, nh, put(moved(on, nn), on, nn, []))

# whether two moves are one
def same(left: U.Swap, right: U.Swap) -> Bool:
  U.Swap{lo, ln} = left
  U.Swap{ro, rn} = right
  Bool.and(String.eq(lo, ro), String.eq(ln, rn))

# whether a list holds a move
def has(ss: List<&2, U.Swap>, +sw: U.Swap) -> Bool:
  match ss:
    case []:
      False{}
    case hd <> tl:
      rest = has(tl, sw)
      Bool.or(same(hd, sw), rest)

# a move in front of the rest, unless they hold it
def join.put(held: Bool, sw: U.Swap, rest: List<&2, U.Swap>) -> List<&2, U.Swap>:
  match held:
    case True{}:
      rest
    case False{}:
      sw <> rest

# moves in front of others, each held once, so a move several ledgers make
# is made of each line once
def join(ss: List<&2, U.Swap>, +rest: List<&2, U.Swap>) -> List<&2, U.Swap>:
  match ss:
    case []:
      rest
    case +hd <> tl:
      +all = join(tl, rest)
      join.put(has(all, hd), hd, all)

# ---------------------------------------------------------------------------
# the files git lists, as the add leaves them

# a file's text once it is known whether it is a package's
def next.at(package: Bool, +ss: List<&2, U.Swap>, +text: String) -> String:
  match package:
    case True{}:
      text
    case False{}:
      U.reimport.many(ss, text)

# what a listed file holds after the add: its import lines moved, unless it
# is under `.ez/`, where a committed tree is a package's and not the
# project's (laws/EzTreesAreNoLockRoots.bend)
def next(+at: String, +ss: List<&2, U.Swap>, +text: String) -> String:
  next.at(String.starts_with(at, ".ez/"), ss, text)

# every listed file, so
def sources(+ss: List<&2, U.Swap>, fs: List<&2, W.Source>) -> List<&2, W.Source>:
  match fs:
    case []:
      []
    case W.Source{+at, +text} <> tl:
      W.Source{at, next(at, ss, text)} <> sources(ss, tl)

# a listing with moves to make of it
def listing.moved(+ss: List<&2, U.Swap>, ls: W.Listing) -> W.Listing:
  match ls:
    case W.Listed{fs}:
      W.Listed{sources(ss, fs)}
    case W.Unlisted{why}:
      W.Unlisted{why}

# the listing the lock after the add reads, which is git's when nothing moves
def listing(ss: List<&2, U.Swap>, ls: W.Listing) -> W.Listing:
  match ss:
    case []:
      ls
    case hd <> tl:
      listing.moved(hd <> tl, ls)

# ---------------------------------------------------------------------------
# what is written

# a file written, unless it holds the text already
def write(same: Bool, at: String, text: String, rest: List<&2, P.Effect>) -> List<&2, P.Effect>:
  match same:
    case True{}:
      rest
    case False{}:
      P.Write{at, text} <> rest

# every listed file the moves change, written
def writes.of(+ss: List<&2, U.Swap>, fs: List<&2, W.Source>) -> List<&2, P.Effect>:
  match fs:
    case []:
      []
    case W.Source{+at, +text} <> tl:
      +new = next(at, ss, text)
      write(String.eq(new, text), at, new, writes.of(ss, tl))

# the files of a listing the moves change, written
def writes.listing(+ss: List<&2, U.Swap>, ls: W.Listing) -> List<&2, P.Effect>:
  match ls:
    case W.Listed{fs}:
      writes.of(ss, fs)
    case W.Unlisted{_why}:
      []

# the files written, and then a line that says so, when there is one
def told(es: List<&2, P.Effect>, +dep: M.Dep) -> List<&2, P.Effect>:
  match es:
    case []:
      []
    case hd <> tl:
      List.append(&2, P.Effect, hd <> tl,
        [P.Say{M.dep.name(dep) ++ ": imports now name " ++ spelled(dep)}])

# what the add writes of the files git lists, and says of it: nothing when
# nothing moves. `dep` is the dependency it records.
def writes(ss: List<&2, U.Swap>, ls: W.Listing, +dep: M.Dep) -> List<&2, P.Effect>:
  match ss:
    case []:
      []
    case hd <> tl:
      told(writes.listing(hd <> tl, ls), dep)
