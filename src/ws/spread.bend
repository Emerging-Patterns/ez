# ws/spread: a package `ez add` moves, moved in every ledger of a workspace
# (laws/WorkspaceAddMovesMembers.bend). A workspace has one lock and its
# members have to agree on what they share (laws/WorkspaceOnePinPerSource.bend),
# so an add in one member that moves a package others record moves it in each
# of them, as `ez lock --upgrade` moves a git source for every ledger that
# records it. An entry records the package when it is the same hub package,
# whatever its version, or the same git source, as the root reads it, taken
# from the same entry file. An add given a name, or of a hub package the
# workspace records at more than one version, moves only the version recorded
# under the key it records: the others are there on purpose. It moves that
# version under every key, since an import line names the version and not the
# key, and the add moves the import lines of the whole workspace. Everything
# here is pure: ws/relock.bend plans with it.
import Base
import ../ez/named.bend as Named
import ../ledger/manifest.bend as M
import ../ledger/render.bend as Rend
import ../ledger/upgrade.bend as U
import ../pkg/path.bend as Path
import ../lock/plan.bend as LP
import ../lock/book.bend as Book
import ../lock/asks.bend as Asks
import ../add/moves.bend as Mvs
import ./workspace.bend as W
import ./joint.bend as J
import ./up.bend as Up

# what an add moves: the pins it replaces, and the dependency it records, as
# the root reads it
type Moving is Data:
  Moving{olds: List<&2, String>, dep: M.Dep}

# ---------------------------------------------------------------------------
# which entries

# whether two name parts are one that names something
def part.eq(+own: String, +part: String) -> Bool:
  Bool.and(Bool.not(String.is_empty(part)), String.eq(own, part))

# the version a source is a hub package at, when it is one of this name part
def version(src: M.Source, +part: String) -> List<&2, String>:
  match src:
    case M.Hub{+nv}:
      Bool.pick(List<&2, String>, part.eq(Named.hub.part(nv), part), [nv], [])
    case M.Git{_url, _rev, _tag, _root, _nar, _vend}:
      []
    case M.Member{_path, _nv}:
      []

# every version entries record a hub package of this name part at
def versions(ds: List<&2, M.Dep>, +part: String) -> List<&2, String>:
  match ds:
    case []:
      []
    case M.Dep{_n, _h, _e, src} <> tl:
      List.append(&2, String, version(src, part), versions(tl, part))

# whether one of these versions is another than this one
def differs(vs: List<&2, String>, +nv: String) -> Bool:
  match vs:
    case []:
      False{}
    case hd <> tl:
      rest = differs(tl, nv)
      Bool.or(Bool.not(String.eq(hd, nv)), rest)

# whether these are more than one version
def apart(vs: List<&2, String>) -> Bool:
  match vs:
    case []:
      False{}
    case +hd <> tl:
      differs(tl, hd)

# what a source is pinned at: a hub package's `<name>@<version>`, a git
# source's commit, "" for a workspace member
def pin(src: M.Source) -> String:
  match src:
    case M.Hub{nv}:
      nv
    case M.Git{_url, rev, _tag, _root, _nar, _vend}:
      rev
    case M.Member{_path, _nv}:
      ""

# whether a pin is one of these
def held(ps: List<&2, String>, +at: String) -> Bool:
  match ps:
    case []:
      False{}
    case hd <> tl:
      rest = held(tl, at)
      Bool.or(String.eq(hd, at), rest)

# a pin in front of the rest, once it is known whether the add replaces it
def pins.put(hit: Bool, at: String, rest: List<&2, String>) -> List<&2, String>:
  match hit:
    case True{}:
      at <> rest
    case False{}:
      rest

# what entries are pinned at: those of every key, or of one
def pins(+every: Bool, +key: String, ds: List<&2, M.Dep>) -> List<&2, String>:
  match ds:
    case []:
      []
    case +hd <> tl:
      pins.put(Bool.or(every, String.eq(M.dep.name(hd), key)), pin(M.source.dep(hd)), pins(every, key, tl))

# the pins an add replaces, of the entries the workspace records before it:
# those of the key it records when it was given a name or the workspace
# records more than one version, else every one
def olds(+rename: String, +key: String, several: Bool, ds: List<&2, M.Dep>) -> List<&2, String>:
  pins(Bool.and(String.is_empty(rename), Bool.not(several)), key, ds)

# ---------------------------------------------------------------------------
# one entry

# an entry with what the add records, once it is known whether it records
# the package added: its own key, and for a git source its own url and vendor
# bit (`Up.source.back`)
def repin.put(hit: Bool, whole: M.Dep, src: M.Source, dep: M.Dep) -> M.Dep:
  match hit:
    case True{}:
      M.Dep{key, _h, _e, _s} = whole
      M.Dep{_n, nh, ne, _src} = dep
      M.Dep{key, nh, ne, src}
    case False{}:
      whole

# an entry for a hub package, against the source the add records
def repin.hub(src: M.Source, +named: String, +whole: M.Dep, +dep: M.Dep) -> M.Dep:
  match src:
    case M.Hub{+nv}:
      repin.put(part.eq(Named.hub.part(named), Named.hub.part(nv)), whole, M.Hub{nv}, dep)
    case M.Git{_url, _rev, _tag, _root, _nar, _vend}:
      whole
    case M.Member{_path, _nv}:
      whole

# an entry for a git source of the url `at`, as the root reads it, against the
# source the add records
def repin.git(src: M.Source, +at: String, +whole: M.Dep, +dep: M.Dep) -> M.Dep:
  match src:
    case M.Hub{_nv}:
      whole
    case M.Git{+url, rev, tag, root, nar, vend}:
      repin.put(Bool.and(String.eq(at, url), String.eq(M.dep.entry(whole), M.dep.entry(dep))),
        whole, Up.source.back(M.source.dep(whole), M.Git{url, rev, tag, root, nar, vend}), dep)
    case M.Member{_path, _nv}:
      whole

# an entry by its source
def repin.src(src: M.Source, +dir: String, +whole: M.Dep, +dep: M.Dep) -> M.Dep:
  match src:
    case M.Hub{+nv}:
      repin.hub(M.source.dep(dep), nv, whole, dep)
    case M.Git{+url, _rev, _tag, _root, _nar, _vend}:
      repin.git(M.source.dep(dep), Path.anchor(dir, url), whole, dep)
    case M.Member{_path, _nv}:
      whole

# an entry, once it is known whether the add replaces what it is pinned at
def repin.at(hit: Bool, +dir: String, +own: M.Dep, +dep: M.Dep) -> M.Dep:
  match hit:
    case True{}:
      repin.src(M.source.dep(own), dir, own, dep)
    case False{}:
      own

# an entry of the ledger in `dir` after an add
def repin(+dir: String, +own: M.Dep, mv: Moving) -> M.Dep:
  Moving{olds, +dep} = mv
  repin.at(held(olds, pin(M.source.dep(own))), dir, own, dep)

# ---------------------------------------------------------------------------
# one ledger

# every entry of a ledger, so
def repins(+dir: String, ds: List<&2, M.Dep>, +mv: Moving) -> List<&2, M.Dep>:
  match ds:
    case []:
      []
    case hd <> tl:
      repin(dir, hd, mv) <> repins(dir, tl, mv)

# a ledger after the add
def repin.ledger(+dir: String, mm: M.Manifest, +mv: Moving) -> M.Manifest:
  M.Manifest{name, entry, bin, hub, pubas, pubver, ds, ts} = mm
  M.Manifest{name, entry, bin, hub, pubas, pubver, repins(dir, ds, mv), ts}

# a ledger, once it is known whether the add moves an entry of it
def book.put(same: Bool, old: Book.Book, new: Book.Book) -> Book.Book:
  match same:
    case True{}:
      old
    case False{}:
      new

# a ledger after the add: as it was when no entry of it moves, and otherwise
# rendered with them moved, as what was asked for (lock/asks.bend)
def book.read(
  rd: M.Read,
  +dir: String,
  +book: Book.Book,
  +mv: Moving,
  render: M.Manifest -> String
) -> Book.Book:
  match rd:
    case M.Bad{_why}:
      book
    case M.Good{+mm}:
      +next = repin.ledger(dir, mm, mv)
      book.put(String.eq(Rend.show(next), Rend.show(mm)), book,
        Asks.book(render(Asks.ledger(Asks.written(Some{book}), next)), next))

# a member's ledger after the add
def member.book(+dir: String, +book: Book.Book, +mv: Moving) -> Book.Book:
  book.read(Book.read(book), dir, book, mv, mm => Rend.show(mm))

# the root's ledger after the add, keeping its `[workspace]` table
def root.book(+spec: W.Spec, +book: Book.Book, +mv: Moving) -> Book.Book:
  book.read(Book.read(book), "", book, mv, mm => Up.root.text(mm, spec, W.root.of(Book.text(book))))

# ---------------------------------------------------------------------------
# every ledger under the root

# a listed ez.toml after the add, once it is known whether it is a member's
def found.put(member: Bool, +dir: String, +at: String, +book: Book.Book, +mv: Moving) -> J.Found:
  match member:
    case True{}:
      J.Found{at, member.book(dir, book, mv)}
    case False{}:
      J.Found{at, book}

# a listed ez.toml after the add, by the ledger it is
def found.at(
  lg: Maybe<&2, W.Ledger>,
  +dirs: List<&2, List<&2, String>>,
  +at: String,
  +book: Book.Book,
  +mv: Moving
) -> J.Found:
  match lg:
    case None{}:
      J.Found{at, book}
    case Some{+ll}:
      found.put(W.has(dirs, W.ledger.dir(ll)), W.segs.text(W.ledger.dir(ll)), at, book, mv)

# every listed ez.toml after the add, `dirs` the members' directories
def founds(fs: List<&2, J.Found>, +dirs: List<&2, List<&2, String>>, +mv: Moving) -> List<&2, J.Found>:
  match fs:
    case []:
      []
    case J.Found{+at, +book} <> tl:
      found.at(W.ledger.of(at, Book.text(book)), dirs, at, book, mv) <> founds(tl, dirs, mv)

# the members' directories, none when the member set is refused, which the
# join refuses too
def dirs.of(ms: W.Members) -> List<&2, List<&2, String>>:
  match ms:
    case W.Refused{_why}:
      []
    case W.Members{_root, ds}:
      ds

# the members' directories of a workspace
def dirs(+spec: W.Spec, +book: Book.Book, +fs: List<&2, J.Found>) -> List<&2, List<&2, String>>:
  dirs.of(W.members(spec, W.root.of(Book.text(book)), J.ledgers(fs)))

# ---------------------------------------------------------------------------
# what is written

# the line that says a ledger moved too
def says(+name: String, +at: String) -> String:
  name ++ ": moved in " ++ at ++ " too"

# a ledger written, with the line that says so, once it is known whether its
# text is the one it holds
def write.put(same: Bool, +name: String, +at: String, +new: String, rest: List<&2, LP.Effect>) -> List<&2, LP.Effect>:
  match same:
    case True{}:
      rest
    case False{}:
      LP.Write{at, new} <> (LP.Say{says(name, at)} <> rest)

# a ledger written when the add changed it
def write(+name: String, +at: String, +old: String, +new: String, rest: List<&2, LP.Effect>) -> List<&2, LP.Effect>:
  write.put(String.eq(new, old), name, at, new, rest)

# a listed ledger written, from what it held to what it holds
def write.found(+name: String, od: J.Found, nd: J.Found, rest: List<&2, LP.Effect>) -> List<&2, LP.Effect>:
  J.Found{+at, +old} = od
  J.Found{_at, +new} = nd
  write(name, at, Book.text(old), Book.text(new), rest)

# every listed ledger the add changed, written: `os` as they were and `ns` as
# the lock reads them, which are the same files in the same order
def writes(+name: String, os: List<&2, J.Found>, ns: List<&2, J.Found>) -> List<&2, LP.Effect>:
  match os ns:
    case Nil{} _:
      []
    case Con{_o, _ot} Nil{}:
      []
    case Con{od, ot} Con{nd, nt}:
      rest = writes(name, ot, nt)
      write.found(name, od, nd, rest)

# ---------------------------------------------------------------------------
# the imports

# what the entries of a ledger are imported by, moved to what they move to
def swaps.deps(+dir: String, ds: List<&2, M.Dep>, +mv: Moving) -> List<&2, U.Swap>:
  match ds:
    case []:
      []
    case +hd <> tl:
      Mvs.join(Mvs.of(hd, repin(dir, hd, mv)), swaps.deps(dir, tl, mv))

# and of a ledger as it was read
def swaps.read(rd: M.Read, +dir: String, +mv: Moving) -> List<&2, U.Swap>:
  match rd:
    case M.Bad{_why}:
      []
    case M.Good{mm}:
      swaps.deps(dir, J.deps.of(mm), mv)

# and of a listed ez.toml, once it is known whether it is a member's
def swaps.put(member: Bool, +dir: String, +book: Book.Book, +mv: Moving) -> List<&2, U.Swap>:
  match member:
    case True{}:
      swaps.read(Book.read(book), dir, mv)
    case False{}:
      []

# and by the ledger it is
def swaps.at(
  lg: Maybe<&2, W.Ledger>,
  +dirs: List<&2, List<&2, String>>,
  +book: Book.Book,
  +mv: Moving
) -> List<&2, U.Swap>:
  match lg:
    case None{}:
      []
    case Some{+ll}:
      swaps.put(W.has(dirs, W.ledger.dir(ll)), W.segs.text(W.ledger.dir(ll)), book, mv)

# and of every listed ez.toml
def swaps.founds(fs: List<&2, J.Found>, +dirs: List<&2, List<&2, String>>, +mv: Moving) -> List<&2, U.Swap>:
  match fs:
    case []:
      []
    case J.Found{+at, +book} <> tl:
      Mvs.join(swaps.at(W.ledger.of(at, Book.text(book)), dirs, book, mv), swaps.founds(tl, dirs, mv))

# ---------------------------------------------------------------------------
# every entry, for the versions they record

# the dependencies of a ledger as it was read
def entries.read(rd: M.Read) -> List<&2, M.Dep>:
  match rd:
    case M.Bad{_why}:
      []
    case M.Good{mm}:
      J.deps.of(mm)

# and of a listed ez.toml, once it is known whether it is a member's
def entries.put(member: Bool, +book: Book.Book) -> List<&2, M.Dep>:
  match member:
    case True{}:
      entries.read(Book.read(book))
    case False{}:
      []

# and by the ledger it is
def entries.at(lg: Maybe<&2, W.Ledger>, +dirs: List<&2, List<&2, String>>, +book: Book.Book) -> List<&2, M.Dep>:
  match lg:
    case None{}:
      []
    case Some{ll}:
      entries.put(W.has(dirs, W.ledger.dir(ll)), book)

# and of every listed ez.toml
def entries.founds(fs: List<&2, J.Found>, +dirs: List<&2, List<&2, String>>) -> List<&2, M.Dep>:
  match fs:
    case []:
      []
    case J.Found{+at, +book} <> tl:
      List.append(&2, M.Dep, entries.at(W.ledger.of(at, Book.text(book)), dirs, book), entries.founds(tl, dirs))

# whether entries record the hub package a source is at more than one version
def several(src: M.Source, ds: List<&2, M.Dep>) -> Bool:
  match src:
    case M.Hub{+nv}:
      apart(versions(ds, Named.hub.part(nv)))
    case M.Git{_url, _rev, _tag, _root, _nar, _vend}:
      False{}
    case M.Member{_path, _nv}:
      False{}
