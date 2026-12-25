# the ledger a plain lock was made from is what the next one reads, with every
# ask answered by the lock the first wrote, so the next resolves nothing
import Base
import ../../src/check/eq.bend as Eq
import ../../src/ledger/manifest.bend as M
import ../../src/lock/lock.bend as L
import ../../src/lock/book.bend as Book
import ../../src/lock/up.bend as Up
import ../../src/lock/open.bend as Open
import ../../src/lock/plan.bend as P
import ../../src/lock/world.bend as W
import ../../laws/LockPinsReadBack.bend as L1
import ../../laws/OpenAskResolved.bend as L2
import ../../laws/defs/LockInputs.bend as D1
import ../../laws/defs/SectionsGivenOnce.bend as D2
import ../../laws/defs/WorldAfterLock.bend as D3
import ../LockPinsReadBack.bend as PLockPinsReadBack
import ../OpenAskResolved.bend as POpenAskResolved

# LAW: a settled ledger is the asks it was settled from
law settled_is_asks:
  for done: Bool
  for name: String
  for mm: M.Manifest
  for +got: M.Manifest
  for e: {Book.settle.go(done, name, mm) == M.Good{got} : M.Read}
  {M.Good{mm} == M.Good{got} : M.Read}

def settled_is_asks(done, name, mm, got, e):
  match done:
    case True{}:
      e
    case False{}:
      Eq.bit.absurd(&2, {M.Good{mm} == M.Good{got} : M.Read},
        Equal.cong(M.Read, Bool, r => D1.ledger.good(r),
          M.Bad{name ++ " has no hash, and ez.lock.toml holds none for what it asks; run `ez lock`"}, M.Good{got}, e))

# LAW: so a ledger that reads is its asks with their pins
law asked_when_read.at:
  for +dir: String
  for asks: M.Read
  for pn: L.Pins
  for +got: M.Manifest
  for e: {Book.pinned(dir, asks, pn) == M.Good{got} : M.Read}
  {Book.filled(dir, asks, pn) == M.Good{got} : M.Read}

def asked_when_read.at(dir, asks, pn, got, e):
  match asks:
    case M.Bad{_why}:
      e
    case M.Good{M.Manifest{name, entry, bin, hub, pubas, pubver, ds, ts}}:
      match pn:
        case L.Pins{+rds, +rts}:
          +fd = Book.deps.fill(dir, ds, rds)
          settled_is_asks(String.is_empty(Book.open(fd)), Book.open(fd),
            M.Manifest{name, entry, bin, hub, pubas, pubver, fd, Book.tools.fill(dir, ts, rts)}, got, e)

law asked_when_read:
  for book: Book.Book
  for +got: M.Manifest
  for e: {Book.read(book) == M.Good{got} : M.Read}
  {Book.asked(book) == M.Good{got} : M.Read}

def asked_when_read(book, got, e):
  match book:
    case Book.Book{text, +dir, pn}:
      asked_when_read.at(dir, M.parse(text), pn, got, e)

# an ez.toml beside the lock made from a ledger
def beside(book: Book.Book, led: M.Read) -> Book.Book:
  Book.Book{Book.text(book), "", D3.pins.back(led)}

# LAW: a ledger with nothing open, locked, is read by the next lock with
# nothing open
law shut_relocks:
  for +dir: String
  for +text: String
  for +pn: L.Pins
  for +mm: M.Manifest
  for +rs: List<&2, Up.Reply>
  for +good: {Book.read(Book.Book{text, dir, pn}) == M.Good{mm} : M.Read}
  for shut: {Open.closed(Book.asked(Book.Book{text, dir, pn})) == True{} : Bool}
  for on: D2.GivenOnce()
  {Open.next(Book.Book{text, "", D3.pins.back(M.Good{mm})}, rs) == Up.plain(M.Good{mm}) : Up.Next}

def shut_relocks(dir, text, pn, mm, rs, good, shut, on):
  +now : Book.Book = Book.Book{text, dir, pn}
  +later : Book.Book = Book.Book{text, "", D3.pins.back(M.Good{mm})}
  +back = L1.relocked_reads(dir, text, pn, mm, good, on(text))
  +full = Equal.trans(Bool, Open.closed(M.Good{mm}), Open.closed(Book.asked(now)), True{},
    Equal.cong(M.Read, Bool, r => Open.closed(r), M.Good{mm}, Book.asked(now),
      Equal.sym(M.Read, Book.asked(now), M.Good{mm}, asked_when_read(now, mm, good))), shut)
  +still = Equal.trans(Bool, Open.closed(Book.asked(later)), Open.closed(M.Good{mm}), True{},
    Equal.cong(M.Read, Bool, r => Open.closed(r), Book.asked(later), M.Good{mm}, asked_when_read(later, mm, back)),
        full)
  Equal.trans(Up.Next, Open.next(later, rs), Up.plain(Book.read(later)), Up.plain(M.Good{mm}),
    L2.closed_reads_as_is(later, rs, still),
    Equal.cong(M.Read, Up.Next, r => Up.plain(r), Book.read(later), M.Good{mm}, back))

# whether a decision is a ledger to lock: it does not refuse, and was read
def fine(+nx: Up.Next) -> Bool:
  Bool.and(String.is_empty(Up.next.stop(nx)), D1.ledger.good(Up.next.model(nx)))

# LAW: the same for what the ledger read as, whatever that is
law read_relocks:
  for +dir: String
  for +text: String
  for +pn: L.Pins
  for +rs: List<&2, Up.Reply>
  for led: M.Read
  for good: {Book.read(Book.Book{text, dir, pn}) == led : M.Read}
  for shut: {Open.closed(Book.asked(Book.Book{text, dir, pn})) == True{} : Bool}
  for on: D2.GivenOnce()
  for ok: {D1.ledger.good(led) == True{} : Bool}
  {Open.next(Book.Book{text, "", D3.pins.back(led)}, rs) == Up.plain(led) : Up.Next}

def read_relocks(dir, text, pn, rs, led, good, shut, on, ok):
  match led:
    case M.Good{+mm}:
      shut_relocks(dir, text, pn, mm, rs, good, shut, on)
    case M.Bad{+why}:
      Eq.bit.absurd(&2, {Open.next(Book.Book{text, "", D3.pins.back(M.Bad{why})}, rs) == Up.plain(M.Bad{why})
        : Up.Next}, ok)

# LAW: a ledger whose asks were resolved
law ready_relocks:
  for +dir: String
  for +text: String
  for +pn: L.Pins
  for +rs: List<&2, Up.Reply>
  for says: List<&2, String>
  for trees: List<&2, Up.Laid>
  for bit: Bool
  for shut: {Open.closed(Book.asked(Book.Book{text, dir, pn})) == bit : Bool}
  for on: D2.GivenOnce()
  for ok: {fine(Open.ready(bit, Book.read(Book.Book{text, dir, pn}), says, trees)) == True{} : Bool}
  {Open.next(Book.Book{text, "", D3.pins.back(Up.next.model(Open.ready(bit,
      Book.read(Book.Book{text, dir, pn}), says, trees)))}, rs)
    == Up.plain(Up.next.model(Open.ready(bit, Book.read(Book.Book{text, dir, pn}), says, trees))) : Up.Next}

def ready_relocks(dir, text, pn, rs, _says, _trees, bit, shut, on, ok):
  match bit:
    case True{}:
      read_relocks(dir, text, pn, rs, Book.read(Book.Book{text, dir, pn}), {==}, shut, on, ok)
    case False{}:
      Eq.bit.absurd(&2, {Open.next(Book.Book{text, "", D3.pins.back(Book.read(Book.Book{text, dir, pn}))}, rs)
        == Up.plain(Book.read(Book.Book{text, dir, pn})) : Up.Next}, ok)

# LAW: or one with questions still open, which is none to lock
law waits_relocks:
  for asks: List<&2, Up.Ask>
  for +dir: String
  for +text: String
  for pn: L.Pins
  for ds: List<&2, M.Dep>
  for ts: List<&2, M.Cli>
  for says: List<&2, String>
  for trees: List<&2, Up.Laid>
  for +rs: List<&2, Up.Reply>
  for on: D2.GivenOnce()
  for ok: {fine(Open.waits(asks, Book.Book{text, dir, pn}, ds, ts, says, trees)) == True{} : Bool}
  {Open.next(Book.Book{text, "", D3.pins.back(Up.next.model(
      Open.waits(asks, Book.Book{text, dir, pn}, ds, ts, says, trees)))}, rs)
    == Up.plain(Up.next.model(Open.waits(asks, Book.Book{text, dir, pn}, ds, ts, says, trees))) : Up.Next}

def waits_relocks(asks, dir, text, pn, ds, ts, says, trees, rs, on, ok):
  match asks:
    case []:
      match pn:
        case L.Pins{+hds, +hts}:
          +more : L.Pins = L.Pins{List.append(&2, M.Dep, ds, hds), List.append(&2, M.Cli, ts, hts)}
          ready_relocks(dir, text, more, rs, says, trees, Open.closed(Book.asked(Book.Book{text, dir, more})), {==},
              on, ok)
    case +hd <> +tl:
      Eq.bit.absurd(&2, {Open.next(Book.Book{text, "", D3.pins.back(Up.next.model(
          Open.waits(hd <> tl, Book.Book{text, dir, pn}, ds, ts, says, trees)))}, rs)
        == Up.plain(Up.next.model(Open.waits(hd <> tl, Book.Book{text, dir, pn}, ds, ts, says, trees))) : Up.Next}, ok)

# LAW: so one that was refused is none to lock either
law settled_relocks:
  for none: Bool
  for +bad: String
  for found: Open.Found
  for +dir: String
  for +text: String
  for +pn: L.Pins
  for +rs: List<&2, Up.Reply>
  for on: D2.GivenOnce()
  for ok: {fine(Open.settled(none, bad, found, Book.Book{text, dir, pn})) == True{} : Bool}
  {Open.next(Book.Book{text, "", D3.pins.back(Up.next.model(
      Open.settled(none, bad, found, Book.Book{text, dir, pn})))}, rs)
    == Up.plain(Up.next.model(Open.settled(none, bad, found, Book.Book{text, dir, pn}))) : Up.Next}

def settled_relocks(none, bad, found, dir, text, pn, rs, on, ok):
  match none:
    case True{}:
      match found:
        case Open.Found{ds, ts, says, trees, asks, _why}:
          waits_relocks(asks, dir, text, pn, ds, ts, says, trees, rs, on, ok)
    case False{}:
      +led = Book.read(Book.Book{text, dir, pn})
      Eq.bit.absurd(&2, {Open.next(Book.Book{text, "", D3.pins.back(led)}, rs) == Up.plain(led) : Up.Next},
        Equal.trans(Bool, False{}, Bool.and(String.is_empty(Up.halt.why(bad)), D1.ledger.good(led)), True{},
          Equal.cong(Bool, Bool, bb => Bool.and(bb, D1.ledger.good(led)), False{}, String.is_empty(Up.halt.why(bad)),
            Equal.sym(Bool, String.is_empty(Up.halt.why(bad)), False{}, POpenAskResolved.halt_said(bad))), ok))

# LAW: so the ledger the asks resolved to
law resolve_relocks:
  for asks: M.Read
  for +dir: String
  for +text: String
  for +pn: L.Pins
  for +rs: List<&2, Up.Reply>
  for +rs2: List<&2, Up.Reply>
  for ea: {asks == Book.asked(Book.Book{text, dir, pn}) : M.Read}
  for on: D2.GivenOnce()
  for ok: {fine(Open.resolve(asks, Book.Book{text, dir, pn}, rs)) == True{} : Bool}
  {Open.next(Book.Book{text, "", D3.pins.back(Up.next.model(Open.resolve(asks, Book.Book{text, dir, pn}, rs)))}, rs2)
    == Up.plain(Up.next.model(Open.resolve(asks, Book.Book{text, dir, pn}, rs))) : Up.Next}

def resolve_relocks(asks, dir, text, pn, rs, rs2, ea, on, ok):
  match asks:
    case M.Bad{+why}:
      read_relocks(dir, text, pn, rs2, Book.read(Book.Book{text, dir, pn}), {==},
        Equal.cong(M.Read, Bool, r => Open.closed(r), Book.asked(Book.Book{text, dir, pn}), M.Bad{why},
          Equal.sym(M.Read, M.Bad{why}, Book.asked(Book.Book{text, dir, pn}), ea)), on, ok)
    case M.Good{M.Manifest{_n, _e, _b, +hub, _pa, _pv, ds, ts}}:
      +found = Open.deps.walk(ds, dir, M.hub.or(hub), rs, Open.tools.walk(ts, dir, rs))
      settled_relocks(String.is_empty(Open.found.bad(found)), Open.found.bad(found), found, dir, text, pn, rs2, on, ok)

# LAW: with something open or not
law next_relocks.at:
  for shut: Bool
  for +dir: String
  for +text: String
  for +pn: L.Pins
  for +rs: List<&2, Up.Reply>
  for +rs2: List<&2, Up.Reply>
  for es: {Open.closed(Book.asked(Book.Book{text, dir, pn})) == shut : Bool}
  for on: D2.GivenOnce()
  for ok: {fine(Open.next.at(shut, Book.asked(Book.Book{text, dir, pn}), Book.Book{text, dir, pn}, rs)) == True{}
    : Bool}
  {Open.next(Book.Book{text, "", D3.pins.back(Up.next.model(Open.next.at(shut, Book.asked(Book.Book{text, dir, pn}),
      Book.Book{text, dir, pn}, rs)))}, rs2)
    == Up.plain(Up.next.model(Open.next.at(shut, Book.asked(Book.Book{text, dir, pn}), Book.Book{text, dir, pn}, rs)))
    : Up.Next}

def next_relocks.at(shut, dir, text, pn, rs, rs2, es, on, ok):
  match shut:
    case True{}:
      read_relocks(dir, text, pn, rs2, Book.read(Book.Book{text, dir, pn}), {==}, es, on, ok)
    case False{}:
      resolve_relocks(Book.asked(Book.Book{text, dir, pn}), dir, text, pn, rs, rs2, {==}, on, ok)

# LAW: a lock that did not refuse was made from a ledger that was read
law fine_when_made:
  for nx: Up.Next
  for +listing: W.Listing
  for +replies: List<&2, W.Reply>
  for ok: {P.refuses.doc(P.decide(W.inputs.of(nx, listing, replies))) == False{} : Bool}
  {fine(nx) == True{} : Bool}

def fine_when_made(nx, _listing, _replies, ok):
  match nx:
    case Up.Next{M.Good{_mm}, _moved, SNil{}, _asks, _trees, _vends, _says, _edits, _found, _drops, _swaps}:
      {==}
    case Up.Next{M.Bad{_why}, _moved, SNil{}, _asks, _trees, _vends, _says, _edits, _found, _drops, _swaps}:
      Eq.bit.absurd2(&2, {False{} == True{} : Bool}, ok)
    case Up.Next{_model, _moved, SCon{_c, _cs}, _asks, _trees, _vends, _says, _edits, _found, _drops, _swaps}:
      Eq.bit.absurd2(&2, {False{} == True{} : Bool}, ok)

# LAW: the ledger a plain lock leaves, ez.toml as it was beside the lock it
# wrote, is one the next plain lock is made from as it reads: the ledger the
# first was made from
law plain_relocks:
  for ledger: Maybe<&2, Book.Book>
  for +ups: List<&2, Up.Reply>
  for on: D2.GivenOnce()
  for ok: {fine(W.next.plain(ledger, ups)) == True{} : Bool}
  {W.next.plain(D3.relocked(ledger, Up.next.model(W.next.plain(ledger, ups))), ups)
    == Up.plain(Up.next.model(W.next.plain(ledger, ups))) : Up.Next}

def plain_relocks(ledger, ups, on, ok):
  match ledger:
    case None{}:
      {==}
    case Some{Book.Book{+text, +dir, +pn}}:
      next_relocks.at(Open.closed(Book.asked(Book.Book{text, dir, pn})), dir, text, pn, ups, ups, {==}, on, ok)
