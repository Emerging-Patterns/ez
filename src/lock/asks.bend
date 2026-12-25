# lock/asks: the ledger a command leaves, written as what was asked
# (laws/WrittenLedgerIsAsks.bend, laws/WrittenLedgerReadsBack.bend). Every
# command works over the ledger with its pins, which is ez.toml read beside
# its lock (lock/book.bend). What it writes back is two files: ez.toml, which
# says only what a person asked for, and the lock, which says what that
# resolved to. This is the first of them; the lock's `[deps.*]` and
# `[tools.*]` tables are the second (lock/lock.bend). The design is
# docs/rfc/ez-lock-pins.md.
#
# A hub package's section is its `<name>@<version>`, and one asked for by its
# hash alone keeps the hash, which is the ask. A git source's is its repo and
# its tag, or its commit when there is no tag. The entry of a git source is
# written when a person gave one, which is when ez.toml's own section or the
# command line has it. `vendor` says what to commit, so it stays. A workspace
# member's section holds no pin, and stays as it is.
import Base
import ../ledger/manifest.bend as M
import ../ledger/render.bend as Rend
import ./lock.bend as L
import ./book.bend as Book
import ./up.bend as Up

# ---------------------------------------------------------------------------
# what a person wrote

# the dependencies of an ez.toml as its sections are written, with no pin
# from the lock
def deps.of(asks: M.Read) -> List<&2, M.Dep>:
  match asks:
    case M.Bad{_why}:
      []
    case M.Good{mm}:
      M.Manifest{_name, _entry, _bin, _hub, _pubas, _pubver, ds, _ts} = mm
      ds

# the dependencies of the ez.toml a command read, so, none when there is none
def written(ledger: Maybe<&2, Book.Book>) -> List<&2, M.Dep>:
  match ledger:
    case None{}:
      []
    case Some{book}:
      deps.of(M.parse(Book.text(book)))

# whether a person gave a dependency its entry
def gave(+was: List<&2, M.Dep>, +name: String) -> Bool:
  Bool.not(String.is_empty(M.dep.entry(M.find(was, name))))

# ---------------------------------------------------------------------------
# one section

# an entry, when a person gave it
def entry.ask(given: Bool, entry: String) -> String:
  match given:
    case True{}:
      entry
    case False{}:
      ""

# a commit, when it is what was asked for: there is no tag
def rev.ask(untagged: Bool, rev: String) -> String:
  match untagged:
    case True{}:
      rev
    case False{}:
      ""

# a hub package's section: its name, or its hash and its entry when it was
# asked for by its hash alone
def hub.ask(bare: Bool, +nv: String, +name: String, hash: String, entry: String) -> M.Dep:
  match bare:
    case True{}:
      M.Dep{name, hash, entry, M.Hub{nv}}
    case False{}:
      M.Dep{name, "", "", M.Hub{nv}}

# a dependency's section, by its source
def dep.src(src: M.Source, +was: List<&2, M.Dep>, +name: String, hash: String, entry: String) -> M.Dep:
  match src:
    case M.Hub{+nv}:
      hub.ask(String.is_empty(nv), nv, name, hash, entry)
    case M.Git{url, rev, +tag, _root, _nar, vend}:
      M.Dep{name, "", entry.ask(gave(was, name), entry),
        M.Git{url, rev.ask(String.is_empty(tag), rev), tag, ".", "", vend}}
    case M.Member{path, nv}:
      M.Dep{name, hash, entry, M.Member{path, nv}}

# a dependency as what was asked for
def dep.ask(+was: List<&2, M.Dep>, dep: M.Dep) -> M.Dep:
  M.Dep{+name, hash, entry, src} = dep
  dep.src(src, was, name, hash, entry)

# a tool's source as what was asked for, once it is known whether it holds a
# pin the lock holds too. One that does not is left as it was written.
def tool.src(whole: Bool, src: M.Source) -> M.Source:
  match whole:
    case False{}:
      src
    case True{}:
      match src:
        case M.Hub{nv}:
          M.Hub{nv}
        case M.Git{url, rev, +tag, _root, _nar, vend}:
          M.Git{url, rev.ask(String.is_empty(tag), rev), tag, ".", "", vend}
        case M.Member{path, nv}:
          M.Member{path, nv}

# a tool as what was asked for. Its entry and its binary are the ask's own.
def tool.ask(tool: M.Cli) -> M.Cli:
  M.Cli{name, entry, bin, +src} = tool
  M.Cli{name, entry, bin, tool.src(Book.source.whole(src), src)}

# ---------------------------------------------------------------------------
# the ledger

# every dependency, so
def deps.ask(+was: List<&2, M.Dep>, ds: List<&2, M.Dep>) -> List<&2, M.Dep>:
  match ds:
    case []:
      []
    case hd <> tl:
      dep.ask(was, hd) <> deps.ask(was, tl)

# every tool, so
def tools.ask(ts: List<&2, M.Cli>) -> List<&2, M.Cli>:
  match ts:
    case []:
      []
    case hd <> tl:
      tool.ask(hd) <> tools.ask(tl)

# a ledger as what was asked for, `was` the sections a person wrote
def ledger(+was: List<&2, M.Dep>, mm: M.Manifest) -> M.Manifest:
  M.Manifest{name, entry, bin, hub, pubas, pubver, ds, ts} = mm
  M.Manifest{name, entry, bin, hub, pubas, pubver, deps.ask(was, ds), tools.ask(ts)}

# the ez.toml a command writes for a ledger
def show(+was: List<&2, M.Dep>, mm: M.Manifest) -> String:
  Rend.show(ledger(was, mm))

# that ez.toml, beside the pins the command writes in its lock
def book(text: String, mm: M.Manifest) -> Book.Book:
  Book.Book{text, "", L.pins(M.Good{mm})}

# ---------------------------------------------------------------------------
# an upgrade's ez.toml

# the ez.toml of a ledger that was read
def text.read(+was: List<&2, M.Dep>, led: M.Read) -> String:
  match led:
    case M.Bad{_why}:
      ""
    case M.Good{mm}:
      show(was, mm)

# ez.toml among the files an upgrade writes, only when a pin moved, so an
# upgrade that changed nothing does not reformat the file
def edit.toml(moved: Bool, text: Unit -> String, rest: List<&2, Up.Edit>) -> List<&2, Up.Edit>:
  match moved:
    case True{}:
      Up.Edit{"ez.toml", text(Unit{})} <> rest
    case False{}:
      rest

# what an upgrade decided, with the ez.toml it writes among its files
def next(+ledger: Maybe<&2, Book.Book>, +nx: Up.Next) -> Up.Next:
  Up.Next{Up.next.model(nx), Up.next.moved(nx), Up.next.stop(nx), Up.next.asks(nx), Up.next.trees(nx),
    Up.next.vends(nx), Up.next.says(nx),
    edit.toml(Up.next.moved(nx), _u => text.read(written(ledger), Up.next.model(nx)), Up.next.edits(nx)),
    Up.next.found(nx), Up.next.drops(nx), Up.next.swaps(nx)}
