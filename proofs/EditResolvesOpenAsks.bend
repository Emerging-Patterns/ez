# proofs of laws/EditResolvesOpenAsks.bend
import Base
import ../src/ledger/manifest.bend as M
import ../src/lock/book.bend as Book
import ../src/lock/lock.bend as L
import ../src/lock/up.bend as Up
import ../src/lock/open.bend as Open
import ../src/ws/opened.bend as O
import ../laws/OpenAskResolved.bend as LOpenAskResolved
import ../laws/EditResolvesOpenAsks.bend as Laws
import ./OpenAskResolved.bend as POpenAskResolved

# LAW: once nothing is asked, it is the pins or the reason
law settled_of:
  for +book: Book.Book
  for +lock: L.Pins
  for +rs: List<&2, Up.Reply>
  for none: {Up.next.asks(Open.next(book, rs)) == [] : List<&2, Up.Ask>}
  {O.of(book, lock, rs)
    == O.of.stop(String.is_empty(Up.next.stop(Open.next(book, rs))), Open.next(book, rs),
      _u => Open.pins(book, lock, rs)) : O.Opened}

def settled_of(book, lock, rs, none):
  Equal.cong(List<&2, Up.Ask>, O.Opened,
    as => O.of.asks(as, Open.next(book, rs), _u => Open.pins(book, lock, rs)),
    Up.next.asks(Open.next(book, rs)), [], none)

# LAW: and the pins when it goes on
law goes_of:
  for +book: Book.Book
  for +lock: L.Pins
  for +rs: List<&2, Up.Reply>
  for none: {Up.next.asks(Open.next(book, rs)) == [] : List<&2, Up.Ask>}
  for go: {String.is_empty(Up.next.stop(Open.next(book, rs))) == True{} : Bool}
  {O.pins(O.of(book, lock, rs)) == Open.pins(book, lock, rs) : L.Pins}

def goes_of(book, lock, rs, none, go):
  Equal.trans(L.Pins, O.pins(O.of(book, lock, rs)),
    O.pins(O.of.stop(String.is_empty(Up.next.stop(Open.next(book, rs))), Open.next(book, rs),
      _u => Open.pins(book, lock, rs))), Open.pins(book, lock, rs),
    Equal.cong(O.Opened, L.Pins, op => O.pins(op), O.of(book, lock, rs),
      O.of.stop(String.is_empty(Up.next.stop(Open.next(book, rs))), Open.next(book, rs),
        _u => Open.pins(book, lock, rs)), settled_of(book, lock, rs, none)),
    Equal.cong(Bool, L.Pins,
      bb => O.pins(O.of.stop(bb, Open.next(book, rs), _u => Open.pins(book, lock, rs))),
      String.is_empty(Up.next.stop(Open.next(book, rs))), True{}, go))

# LAW: the pins at each answer to whether anything is open
law pins_when:
  for shut: Bool
  for +book: Book.Book
  for +lock: L.Pins
  for +rs: List<&2, Up.Reply>
  for es: {Open.closed(Book.asked(book)) == shut : Bool}
  {Open.pins(book, lock, rs)
    == Open.pins.at(shut, lock, _u => Open.found.of(Book.asked(book), Book.dir(book), rs)) : L.Pins}

def pins_when(shut, book, lock, rs, es):
  Equal.cong(Bool, L.Pins,
    bb => Open.pins.at(bb, lock, _u => Open.found.of(Book.asked(book), Book.dir(book), rs)),
    Open.closed(Book.asked(book)), shut, es)

def Laws.nothing_open_as_is(book, lock, rs, shut):
  +same = LOpenAskResolved.closed_reads_as_is(book, rs, shut)
  Equal.trans(O.Opened, O.of(book, lock, rs), O.Pinned{Open.pins(book, lock, rs), []}, O.Pinned{lock, []},
    Equal.cong(Up.Next, O.Opened, nx => O.of.asks(Up.next.asks(nx), nx, _u => Open.pins(book, lock, rs)),
      Open.next(book, rs), Up.plain(Book.read(book)), same),
    Equal.cong(L.Pins, O.Opened, pn => O.Pinned{pn, []}, Open.pins(book, lock, rs), lock,
      pins_when(True{}, book, lock, rs, shut)))

# LAW: an ending asks nothing
law ending_asks_none:
  for go: Bool
  for +nx: Up.Next
  for pins: Unit -> L.Pins
  {Laws.questions(O.of.stop(go, nx, pins)) == [] : List<&2, Up.Ask>}

def ending_asks_none(go, nx, pins):
  match go:
    case True{}:
      {==}
    case False{}:
      {==}

# LAW: what is asked is what was given to ask
law asks_given:
  for as: List<&2, Up.Ask>
  for +nx: Up.Next
  for pins: Unit -> L.Pins
  {Laws.questions(O.of.asks(as, nx, pins)) == as : List<&2, Up.Ask>}

def asks_given(as, nx, pins):
  match as:
    case []:
      ending_asks_none(String.is_empty(Up.next.stop(nx)), nx, pins)
    case _hd <> _tl:
      {==}

def Laws.asks_what_the_lock_asks(book, lock, rs):
  asks_given(Up.next.asks(Open.next(book, rs)), Open.next(book, rs), _u => Open.pins(book, lock, rs))

def Laws.stops_where_the_lock_stops(book, lock, rs, none, stop):
  Equal.trans(O.Opened, O.of(book, lock, rs),
    O.of.stop(String.is_empty(Up.next.stop(Open.next(book, rs))), Open.next(book, rs),
      _u => Open.pins(book, lock, rs)), O.Stop{Up.next.stop(Open.next(book, rs))},
    settled_of(book, lock, rs, none),
    Equal.cong(Bool, O.Opened, bb => O.of.stop(bb, Open.next(book, rs), _u => Open.pins(book, lock, rs)),
      String.is_empty(Up.next.stop(Open.next(book, rs))), False{}, stop))

# LAW: a ledger read with its own pins is as it was
law pin_held:
  for +book: Book.Book
  {Book.pin(book, Book.held(book)) == book : Book.Book}

def pin_held(book):
  match book:
    case Book.Book{_text, _dir, _held}:
      {==}

# LAW: and read with what was found ahead of them, the ledger the lock is made
# from
law pin_ahead:
  for +book: Book.Book
  for +found: Open.Found
  {Book.pin(book, Open.ahead(Open.found.deps(found), Open.found.tools(found), Book.held(book)))
    == Open.with(book, Open.found.deps(found), Open.found.tools(found)) : Book.Book}

def pin_ahead(book, found):
  match book:
    case Book.Book{_text, _dir, held}:
      match held:
        case L.Pins{_hds, _hts}:
          match found:
            case Open.Found{_ds, _ts, _says, _trees, _asks, _bad}:
              {==}

# LAW: so at each answer to whether anything is open
law reads_when:
  for shut: Bool
  for +book: Book.Book
  for +rs: List<&2, Up.Reply>
  for +es: {Open.closed(Book.asked(book)) == shut : Bool}
  for +go: {String.is_empty(Up.next.stop(Open.next(book, rs))) == True{} : Bool}
  {Book.read(Book.pin(book, Open.pins(book, Book.held(book), rs))) == Up.next.model(Open.next(book, rs)) : M.Read}

def reads_when(shut, book, rs, es, go):
  match shut:
    case True{}:
      %Equal.sym(L.Pins, Open.pins(book, Book.held(book), rs), Book.held(book),
        pins_when(True{}, book, Book.held(book), rs, es))
        : {Book.read(Book.pin(book, _)) == Up.next.model(Open.next(book, rs)) : M.Read}
      %Equal.sym(Book.Book, Book.pin(book, Book.held(book)), book, pin_held(book))
        : {Book.read(_) == Up.next.model(Open.next(book, rs)) : M.Read}
      Equal.sym(M.Read, Up.next.model(Open.next(book, rs)), Book.read(book),
        Equal.cong(Up.Next, M.Read, nx => Up.next.model(nx), Open.next(book, rs), Up.plain(Book.read(book)),
          LOpenAskResolved.closed_reads_as_is(book, rs, es)))
    case False{}:
      +found = Open.found.of(Book.asked(book), Book.dir(book), rs)
      +all = Open.ahead(Open.found.deps(found), Open.found.tools(found), Book.held(book))
      +led = Book.asked(POpenAskResolved.full(book, rs))
      +goes = POpenAskResolved.open_goes(book, rs, es, go)
      %Equal.sym(L.Pins, Open.pins(book, Book.held(book), rs), all,
        pins_when(False{}, book, Book.held(book), rs, es))
        : {Book.read(Book.pin(book, _)) == Up.next.model(Open.next(book, rs)) : M.Read}
      %Equal.sym(Book.Book, Book.pin(book, all), POpenAskResolved.full(book, rs),
        pin_ahead(book, found)) : {Book.read(_) == Up.next.model(Open.next(book, rs)) : M.Read}
      Equal.trans(M.Read, Book.read(POpenAskResolved.full(book, rs)), led, Up.next.model(Open.next(book, rs)),
        POpenAskResolved.shut_reads(POpenAskResolved.full(book, rs), POpenAskResolved.goes.none(Open.next(book, rs),
          led, goes)),
        Equal.sym(M.Read, Up.next.model(Open.next(book, rs)), led,
          POpenAskResolved.goes.made(Open.next(book, rs), led, goes)))

def Laws.reads_as_the_lock_does(book, rs, none, go):
  %Equal.sym(L.Pins, O.pins(O.of(book, Book.held(book), rs)), Open.pins(book, Book.held(book), rs),
    goes_of(book, Book.held(book), rs, none, go))
    : {Book.read(Book.pin(book, _)) == Up.next.model(Open.next(book, rs)) : M.Read}
  reads_when(Open.closed(Book.asked(book)), book, rs, {==}, go)

def Laws.lock_pins_stay(book, ds, ts, rs, none, go, open):
  +found = Open.found.of(Book.asked(book), Book.dir(book), rs)
  Equal.trans(L.Pins, O.pins(O.of(book, L.Pins{ds, ts}, rs)), Open.pins(book, L.Pins{ds, ts}, rs),
    Open.ahead(Open.found.deps(found), Open.found.tools(found), L.Pins{ds, ts}),
    goes_of(book, L.Pins{ds, ts}, rs, none, go), pins_when(False{}, book, L.Pins{ds, ts}, rs, open))

def Laws.pin_keeps_ledger(_text, _dir, _held, _pins):
  {==}

def Laws.own_asks(_own):
  {==}

def Laws.workspace_asks(_at, _rel, _book, _found, _listing, _lock, _own):
  {==}

def Laws.own_lock(_book):
  {==}

def Laws.workspace_lock(_at, _rel, _book, _found, _listing, _lock, _own):
  {==}

def Laws.workspace_pinned(_at, _rel, _book, _found, _listing, _lock, _pins):
  {==}

def Laws.members_pinned(_path, _book, _tl, _pins):
  {==}

def Laws.named_by_the_lock_files(_fs):
  {==}

def Laws.own_home(_here):
  {==}

def Laws.workspace_home(_at, _rel, _book, _found, _listing, _lock, _here):
  {==}

def Laws.own_pinned(_book, _pins):
  {==}

def Laws.own_listing(_listing):
  {==}

def Laws.workspace_listing(_at, _rel, _book, _found, _listing, _lock, _own):
  {==}
