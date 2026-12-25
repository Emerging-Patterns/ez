# `ez add` and `ez remove` run whether or not ez.lock.toml holds a pin for
# everything ez.toml asks for. An ask it holds none for, as when there is no
# lock yet, is resolved first, as a plain `ez lock` resolves it
# (laws/OpenAskResolved.bend), and the command then does what it would have
# done had the lock held that pin. Otherwise it could only send a person to
# `ez lock`, which stops at an import ez.toml does not record and sends them
# back to `ez add`.
#
# In a project of its own the asks are ez.toml's. In a workspace the lock is
# the root's, so they are the joint ledger's (ws/joint.bend), and every ez.toml
# of the workspace is read with what they resolved to.
#
# With nothing open nobody is asked anything and the ledger reads as it did.
# An ask that cannot be resolved stops the command with the reason `ez lock`
# gives, before it has planned any effect, so nothing is written.
#
# Partly proved: that every member's ez.toml has nothing open once it is read
# with the joint ledger's pins is not. One that has is refused, as it was.
#
# also rests on: laws/OpenAskResolved.bend, laws/ResolvedNotAsked.bend
import Base
import ../src/ledger/manifest.bend as M
import ../src/lock/book.bend as Book
import ../src/lock/lock.bend as L
import ../src/lock/up.bend as Up
import ../src/lock/world.bend as W
import ../src/lock/open.bend as Open
import ../src/ws/joint.bend as J
import ../src/ws/relock.bend as Rel
import ../src/ws/opened.bend as O

# LAW: with nothing open the pins are the ones the lock holds, and nothing is
# said
law nothing_open_as_is:
  for +book: Book.Book
  for +lock: L.Pins
  for +rs: List<&2, Up.Reply>
  for +shut: {Open.closed(Book.asked(book)) == True{} : Bool}
  {O.of(book, lock, rs) == O.Pinned{lock, []} : O.Opened}

# the questions still open
def questions(op: O.Opened) -> List<&2, Up.Ask>:
  match op:
    case O.Pinned{_pins, _says}:
      []
    case O.More{asks}:
      asks
    case O.Stop{_why}:
      []

# LAW: what is asked is what a plain `ez lock` asks to resolve them
law asks_what_the_lock_asks:
  for +book: Book.Book
  for +lock: L.Pins
  for +rs: List<&2, Up.Reply>
  {questions(O.of(book, lock, rs)) == Up.next.asks(Open.next(book, rs)) : List<&2, Up.Ask>}

# LAW: where that lock stops, with nothing left to ask, the command stops with
# its reason
law stops_where_the_lock_stops:
  for +book: Book.Book
  for +lock: L.Pins
  for +rs: List<&2, Up.Reply>
  for none: {Up.next.asks(Open.next(book, rs)) == [] : List<&2, Up.Ask>}
  for stop: {String.is_empty(Up.next.stop(Open.next(book, rs))) == False{} : Bool}
  {O.of(book, lock, rs) == O.Stop{Up.next.stop(Open.next(book, rs))} : O.Opened}

# LAW: and where it goes on, ez.toml read with the pins the command goes on
# with is the ledger that lock is made from
law reads_as_the_lock_does:
  for +book: Book.Book
  for +rs: List<&2, Up.Reply>
  for none: {Up.next.asks(Open.next(book, rs)) == [] : List<&2, Up.Ask>}
  for +go: {String.is_empty(Up.next.stop(Open.next(book, rs))) == True{} : Bool}
  {Book.read(Book.pin(book, O.pins(O.of(book, Book.held(book), rs)))) == Up.next.model(Open.next(book, rs)) : M.Read}

# LAW: a pin the lock holds is never dropped: what the asks resolved to goes
# ahead of what it held, whichever lock that is
law lock_pins_stay:
  for +book: Book.Book
  for +ds: List<&2, M.Dep>
  for +ts: List<&2, M.Cli>
  for +rs: List<&2, Up.Reply>
  for none: {Up.next.asks(Open.next(book, rs)) == [] : List<&2, Up.Ask>}
  for go: {String.is_empty(Up.next.stop(Open.next(book, rs))) == True{} : Bool}
  for open: {Open.closed(Book.asked(book)) == False{} : Bool}
  {O.pins(O.of(book, L.Pins{ds, ts}, rs))
    == L.Pins{List.append(&2, M.Dep, Open.found.deps(Open.found.of(Book.asked(book), Book.dir(book), rs)), ds),
      List.append(&2, M.Cli, Open.found.tools(Open.found.of(Book.asked(book), Book.dir(book), rs)), ts)} : L.Pins}

# LAW: reading a ledger with other pins changes neither ez.toml's text nor
# where it is
law pin_keeps_ledger:
  for text: String
  for dir: String
  for held: L.Pins
  for pins: L.Pins
  {Book.pin(Book.Book{text, dir, held}, pins) == Book.Book{text, dir, pins} : Book.Book}

# LAW: in a project of its own the asks are its own ledger's
law own_asks:
  for own: Maybe<&2, Book.Book>
  {O.book(Rel.Own{}, own) == own : Maybe<&2, Book.Book>}

# LAW: and in a workspace they are the joint ledger's
law workspace_asks:
  for at: String
  for rel: List<&2, String>
  for +book: Book.Book
  for +found: List<&2, J.Found>
  for +listing: W.Listing
  for lock: String
  for own: Maybe<&2, Book.Book>
  {O.book(Rel.Inside{Rel.Rooted{at, rel, book, found, listing, lock}}, own)
    == J.joint.book(J.joint(book, found, J.files(listing)), Some{book}) : Maybe<&2, Book.Book>}

# LAW: so are the pins the lock holds: the project's own, and in a workspace
# its root's
law own_lock:
  for book: Book.Book
  {O.lock(Rel.Own{}, Some{book}) == Book.held(book) : L.Pins}

# LAW: which holds one lock, at its root
law workspace_lock:
  for at: String
  for rel: List<&2, String>
  for book: Book.Book
  for found: List<&2, J.Found>
  for listing: W.Listing
  for lock: String
  for own: Maybe<&2, Book.Book>
  {O.lock(Rel.Inside{Rel.Rooted{at, rel, book, found, listing, lock}}, own) == Book.held(book) : L.Pins}

# LAW: a relative repo in the asks is read from the directory they are
# relative to: the project's, where the command runs
law own_home:
  for here: String
  {O.home(Rel.Own{}, here) == here : String}

# LAW: or the workspace root's
law workspace_home:
  for at: String
  for rel: List<&2, String>
  for book: Book.Book
  for found: List<&2, J.Found>
  for listing: W.Listing
  for lock: String
  for here: String
  {O.home(Rel.Inside{Rel.Rooted{at, rel, book, found, listing, lock}}, here) == at : String}

# LAW: the command's own ez.toml is read with the pins
law own_pinned:
  for book: Book.Book
  for pins: L.Pins
  {O.own(Some{book}, pins) == Some{Book.pin(book, pins)} : Maybe<&2, Book.Book>}

# LAW: the workspace root's ledger is read with the pins, and nothing else read of the
# root but the other ledgers changes
law workspace_pinned:
  for at: String
  for rel: List<&2, String>
  for book: Book.Book
  for found: List<&2, J.Found>
  for listing: W.Listing
  for lock: String
  for +pins: L.Pins
  {O.ws(Rel.Inside{Rel.Rooted{at, rel, book, found, listing, lock}}, pins)
    == Rel.Inside{Rel.Rooted{at, rel, Book.pin(book, pins), O.founds(found, pins), listing, lock}} : Rel.Ws}

# LAW: and so is every other ez.toml git lists
law members_pinned:
  for path: String
  for book: Book.Book
  for tl: List<&2, J.Found>
  for +pins: L.Pins
  {O.founds(J.Found{path, book} <> tl, pins) == J.Found{path, Book.pin(book, pins)} <> O.founds(tl, pins)
    : List<&2, J.Found>}

# LAW: a git package is named by the files git lists where the lock is, the
# project's own
law own_listing:
  for listing: W.Listing
  {O.listing(Rel.Own{}, listing) == listing : W.Listing}

# LAW: or the workspace root's
law workspace_listing:
  for at: String
  for rel: List<&2, String>
  for book: Book.Book
  for found: List<&2, J.Found>
  for listing: W.Listing
  for lock: String
  for own: W.Listing
  {O.listing(Rel.Inside{Rel.Rooted{at, rel, book, found, listing, lock}}, own) == listing : W.Listing}

# LAW: which were read already, so they are not asked for
law named_by_the_lock_files:
  for +fs: List<&2, W.Source>
  {Up.sources(O.seeds(W.Listed{fs}), Up.Committed{}) == Up.Srcs{O.found.all(fs)} : Up.Srcs}
