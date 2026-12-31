# ws/opened: the pins `ez add` and `ez remove` read a ledger with
# (laws/EditResolvesOpenAsks.bend). ez.toml says what was asked for and the
# lock what it resolved to (lock/book.bend), so a command that edits the
# ledger needs a pin for every ask. An ask the lock holds none for is
# resolved here as a plain `ez lock` resolves it (lock/open.bend), and the
# command then runs as it would have with that lock. In a workspace the lock
# is the root's, so the asks are the joint ledger's, and every ez.toml read
# from the root is read with what they resolved to.
#
# Everything here is pure: relock/run.bend asks the questions.
import Base
import ../ledger/manifest.bend as M
import ../lock/book.bend as Book
import ../lock/lock.bend as L
import ../lock/open.bend as Open
import ../lock/plan.bend as LP
import ../lock/up.bend as Up
import ../lock/world.bend as LW
import ./joint.bend as J
import ./pin.bend as Pin
import ../ez/target.bend as Tgt
import ./relock.bend as Rel
import ./workspace.bend as W

# what is known of the pins: every one, with what a person is told of those
# just resolved; the questions still open; or why one cannot be resolved
type Opened is Data:
  Pinned{pins: L.Pins, says: List<&2, LP.Effect>}
  More{asks: List<&2, Up.Ask>}
  Stop{why: String}

# the pins, none while they are not known
def pins(op: Opened) -> L.Pins:
  match op:
    case Pinned{pins, _says}:
      pins
    case More{_asks}:
      Book.none()
    case Stop{_why}:
      Book.none()

# what a person is told, as effects
def says(ts: List<&2, String>) -> List<&2, LP.Effect>:
  match ts:
    case []:
      []
    case hd <> tl:
      LP.Say{hd} <> says(tl)

# the pins once nothing is left to ask, or the reason the lock stops
def of.stop(go: Bool, +nx: Up.Next, pins: Unit -> L.Pins) -> Opened:
  match go:
    case True{}:
      Pinned{pins(Unit{}), says(Up.next.says(nx))}
    case False{}:
      Stop{Up.next.stop(nx)}

# the questions still open first
def of.asks(asks: List<&2, Up.Ask>, +nx: Up.Next, pins: Unit -> L.Pins) -> Opened:
  match asks:
    case []:
      of.stop(String.is_empty(Up.next.stop(nx)), nx, pins)
    case hd <> tl:
      More{hd <> tl}

# what is known of a ledger's pins, on the answers so far. `lock` is what
# the lock holds, which a joint ledger does not carry: it is rendered with
# its pins in it.
def of(+book: Book.Book, +lock: L.Pins, +rs: List<&2, Up.Reply>) -> Opened:
  +nx = Open.next(book, rs)
  of.asks(Up.next.asks(nx), nx, _u => Open.pins(book, lock, rs))

# ---------------------------------------------------------------------------
# where the asks are

# the ledger whose asks the lock answers: a project's own, or the joint ledger
# of the workspace it is in
def book(ws: Rel.Ws, own: Maybe<&2, Book.Book>) -> Maybe<&2, Book.Book>:
  match ws:
    case Rel.Own{}:
      own
    case Rel.Inside{root}:
      Rel.Rooted{_at, _rel, +book, found, listing, _lock} = root
      J.joint.book(J.joint(book, found, J.files(listing)), Some{book})

# the pins of an ez.toml's lock, none when there is no ez.toml
def held(led: Maybe<&2, Book.Book>) -> L.Pins:
  match led:
    case None{}:
      Book.none()
    case Some{book}:
      Book.held(book)

# the pins the lock holds: the project's, or the workspace root's
def lock(ws: Rel.Ws, own: Maybe<&2, Book.Book>) -> L.Pins:
  match ws:
    case Rel.Own{}:
      held(own)
    case Rel.Inside{root}:
      Rel.Rooted{_at, _rel, book, _found, _listing, _lock} = root
      Book.held(book)

# the directory that ledger's paths are read from
def home(ws: Rel.Ws, here: String) -> String:
  match ws:
    case Rel.Own{}:
      here
    case Rel.Inside{root}:
      Rel.rooted.at(root)

# the `.bend` files git lists there
def listing(ws: Rel.Ws, own: LW.Listing) -> LW.Listing:
  match ws:
    case Rel.Own{}:
      own
    case Rel.Inside{root}:
      Rel.rooted.listing(root)

# those files, as the lock's question about them is answered
def found.all(fs: List<&2, LW.Source>) -> List<&2, Up.Found>:
  match fs:
    case []:
      []
    case LW.Source{at, text} <> tl:
      Up.Found{at, text} <> found.all(tl)

# the answer known before anything is asked: the files git lists
def seeds(ls: LW.Listing) -> List<&2, Up.Reply>:
  match ls:
    case LW.Listed{fs}:
      [Up.Reply{Up.Committed{}, Up.Files{found.all(fs)}}]
    case LW.Unlisted{why}:
      [Up.Reply{Up.Committed{}, Up.Miss{why}}]

# ---------------------------------------------------------------------------
# the ledgers read with the pins

# an ez.toml, when there is one
def own(led: Maybe<&2, Book.Book>, pins: L.Pins) -> Maybe<&2, Book.Book>:
  match led:
    case None{}:
      None{}
    case Some{book}:
      Some{Book.pin(book, pins)}

# every ez.toml git lists under a root
def founds(fs: List<&2, J.Found>, +pins: L.Pins) -> List<&2, J.Found>:
  match fs:
    case []:
      []
    case J.Found{path, book} <> tl:
      J.Found{path, Book.pin(book, pins)} <> founds(tl, pins)

# a workspace's ledgers
def ws(at: Rel.Ws, +pins: L.Pins) -> Rel.Ws:
  match at:
    case Rel.Own{}:
      Rel.Own{}
    case Rel.Inside{root}:
      Rel.Rooted{dir, rel, book, found, listing, lock} = root
      Rel.Inside{Rel.Rooted{dir, rel, Book.pin(book, pins), founds(found, pins), listing, lock}}

# ---------------------------------------------------------------------------
# the ref an add goes on with

# the dependencies of a joint ledger, none when there is none
def joint.deps(jj: J.Joint) -> List<&2, M.Dep>:
  match jj:
    case J.Lone{}:
      []
    case J.Clash{_why}:
      []
    case J.Joint{mm}:
      M.Manifest{_n, _e, _b, _h, _pa, _pv, ds, _ts} = mm
      ds

# every dependency of a workspace, none for a project of its own
def pins.deps(at: Rel.Ws) -> List<&2, M.Dep>:
  match at:
    case Rel.Own{}:
      []
    case Rel.Inside{root}:
      Rel.Rooted{_dir, _rel, book, found, listing, _lock} = root
      joint.deps(J.joint(book, found, J.files(listing)))

# whether some member was found
def member.found(got: Maybe<&2, J.Member>) -> Bool:
  match got:
    case None{}:
      False{}
    case Some{_mb}:
      True{}

# whether a member of these ledgers has this `[package] name`
def member.read(rd: J.Read, +name: String) -> Bool:
  match rd:
    case J.Unread{_why}:
      False{}
    case J.Read{ms}:
      member.found(J.named(ms, name))

# whether a workspace has a member of this name
def member.named(at: Rel.Ws, +name: String) -> Bool:
  match at:
    case Rel.Own{}:
      False{}
    case Rel.Inside{root}:
      Rel.Rooted{_dir, _rel, book, found, listing, _lock} = root
      member.read(J.resolved(book, found, J.files(listing)), name)

# the ref in a workspace: the one given when the joint ledger could not change
# it, so that it is not made then, and else as its dependencies say
def ref.open(
  plain: Bool,
  +dir: String,
  +home: String,
  +target: String,
  +given: String,
  deps: Unit -> List<&2, M.Dep>
) -> String:
  match plain:
    case True{}:
      given
    case False{}:
      Pin.ref(deps(Unit{}), dir, home, target, given)

# whether no pin of the workspace can change the ref: the target is a hub
# name, or a ref was given
def ref.plain(+target: String, +given: String) -> Bool:
  Bool.or(Tgt.aim.named(Tgt.aim(target)), Bool.not(String.is_empty(given)))

# the ref `ez add <target> [ref]` goes on with: in a workspace, the pin the
# workspace already records for the source (laws/WorkspaceOnePinPerSource.bend)
def ref(at: Rel.Ws, +home: String, +target: String, +given: String) -> String:
  match at:
    case Rel.Own{}:
      given
    case Rel.Inside{root}:
      Rel.Rooted{_dir, rel, book, found, listing, _lock} = root
      ref.open(ref.plain(target, given), W.segs.text(rel), home, target, given,
        _u => joint.deps(J.joint(book, found, J.files(listing))))
