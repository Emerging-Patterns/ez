# that a plain lock that goes on has no question left for a remote
import Base
import ../../src/check/eq.bend as Eq
import ../../src/ledger/manifest.bend as M
import ../../src/lock/up.bend as Up
import ../../src/lock/book.bend as Book
import ../../src/lock/open.bend as Open
import ../../src/lock/world.bend as W
import ../../src/lock/plan.bend as P
import ../../src/relock/relock.bend as R
import ./PlanEffectFacts.bend as M1

# LAW: so of a ledger whose asks were all resolved
law ready_quiet:
  for shut: Bool
  for +read: M.Read
  for says: List<&2, String>
  for trees: List<&2, Up.Laid>
  {Up.next.asks(Open.ready(shut, read, says, trees)) == [] : List<&2, Up.Ask>}

def ready_quiet(shut, _read, _says, _trees):
  match shut:
    case True{}:
      {==}
    case False{}:
      {==}

# LAW: so of the questions still open, which stop it
law waits_quiet:
  for asks: List<&2, Up.Ask>
  for +book: Book.Book
  for ds: List<&2, M.Dep>
  for ts: List<&2, M.Cli>
  for says: List<&2, String>
  for trees: List<&2, Up.Laid>
  for go: {String.is_empty(Up.next.stop(Open.waits(asks, book, ds, ts, says, trees))) == True{} : Bool}
  {Up.next.asks(Open.waits(asks, book, ds, ts, says, trees)) == [] : List<&2, Up.Ask>}

def waits_quiet(asks, book, ds, ts, says, trees, go):
  match asks:
    case []:
      +full = Open.with(book, ds, ts)
      ready_quiet(Open.closed(Book.asked(full)), Book.read(full), says, trees)
    case +hd <> +tl:
      Eq.bit.absurd(&2, {hd <> tl == [] : List<&2, Up.Ask>}, go)

# LAW: so once every ask was looked at
law settled_quiet:
  for none: Bool
  for +bad: String
  for found: Open.Found
  for +book: Book.Book
  for go: {String.is_empty(Up.next.stop(Open.settled(none, bad, found, book))) == True{} : Bool}
  {Up.next.asks(Open.settled(none, bad, found, book)) == [] : List<&2, Up.Ask>}

def settled_quiet(none, _bad, found, book, go):
  match none:
    case True{}:
      match found:
        case Open.Found{ds, ts, says, trees, asks, _why}:
          waits_quiet(asks, book, ds, ts, says, trees, go)
    case False{}:
      {==}

# LAW: so of the asks of a ledger
law resolve_quiet:
  for asks: M.Read
  for +book: Book.Book
  for +rs: List<&2, Up.Reply>
  for go: {String.is_empty(Up.next.stop(Open.resolve(asks, book, rs))) == True{} : Bool}
  {Up.next.asks(Open.resolve(asks, book, rs)) == [] : List<&2, Up.Ask>}

def resolve_quiet(asks, book, rs, go):
  match asks:
    case M.Bad{_why}:
      {==}
    case M.Good{M.Manifest{_n, _e, _b, +hub, _pa, _pv, ds, ts}}:
      +found = Open.deps.walk(ds, Book.dir(book), M.hub.or(hub), rs, Open.tools.walk(ts, Book.dir(book), rs))
      settled_quiet(String.is_empty(Open.found.bad(found)), Open.found.bad(found), found, book, go)

# LAW: so whether or not any is open
law next_quiet:
  for shut: Bool
  for asks: M.Read
  for +book: Book.Book
  for +rs: List<&2, Up.Reply>
  for go: {String.is_empty(Up.next.stop(Open.next.at(shut, asks, book, rs))) == True{} : Bool}
  {Up.next.asks(Open.next.at(shut, asks, book, rs)) == [] : List<&2, Up.Ask>}

def next_quiet(shut, asks, book, rs, go):
  match shut:
    case True{}:
      {==}
    case False{}:
      resolve_quiet(asks, book, rs, go)

# LAW: so of a plain lock
law plain_quiet:
  for ledger: Maybe<&2, Book.Book>
  for +ups: List<&2, Up.Reply>
  for go: {String.is_empty(Up.next.stop(W.next.plain(ledger, ups))) == True{} : Bool}
  {Up.next.asks(W.next.plain(ledger, ups)) == [] : List<&2, Up.Ask>}

def plain_quiet(ledger, ups, go):
  match ledger:
    case None{}:
      {==}
    case Some{+book}:
      +asks = Book.asked(book)
      next_quiet(Open.closed(asks), asks, book, ups, go)

# LAW: a plan refuses exactly when what was decided is a refusal
law made_refuses:
  for +nx: Up.Next
  for +cs: List<&2, String>
  for +js: List<&2, W.Judged>
  for doc: P.Doc
  {R.refuses(P.made(nx, cs, js, doc)) == P.refuses.doc(doc) : Bool}

def made_refuses(_nx, _cs, _js, doc):
  match doc:
    case P.Doc{_text}:
      {==}
    case P.Stop{_why}:
      {==}

# LAW: so a plain lock that goes on has no question left
law plain_answered:
  for +ledger: Maybe<&2, Book.Book>
  for +listing: W.Listing
  for +replies: List<&2, W.Reply>
  for +ups: List<&2, Up.Reply>
  for go: {R.refuses(P.plan.of(W.next.plain(ledger, ups), listing, replies)) == False{} : Bool}
  {Up.next.asks(W.next.plain(ledger, ups)) == [] : List<&2, Up.Ask>}

def plain_answered(ledger, listing, replies, ups, go):
  +nx = W.next.plain(ledger, ups)
  +js = W.judged.of(nx, replies)
  plain_quiet(ledger, ups, M1.mv.stop_empty(nx, listing, replies,
    Equal.trans(Bool, P.refuses.doc(P.decide(W.inputs.of(nx, listing, replies))),
      R.refuses(P.plan.of(nx, listing, replies)), False{},
      Equal.sym(Bool, R.refuses(P.plan.of(nx, listing, replies)),
        P.refuses.doc(P.decide(W.inputs.of(nx, listing, replies))),
        made_refuses(nx, P.fetched(W.replies.of(nx, replies)), js, P.decide(W.inputs.of(nx, listing, replies)))), go)))

# LAW: so one that has a question left refuses, by whether it does
law plain_open.at:
  for refused: Bool
  for +ledger: Maybe<&2, Book.Book>
  for +listing: W.Listing
  for +replies: List<&2, W.Reply>
  for +ups: List<&2, Up.Reply>
  for eq: {R.refuses(P.plan.of(W.next.plain(ledger, ups), listing, replies)) == refused : Bool}
  for left: {List.is_empty(&2, Up.Ask, Up.next.asks(W.next.plain(ledger, ups))) == False{} : Bool}
  {refused == True{} : Bool}

def plain_open.at(refused, ledger, listing, replies, ups, eq, left):
  match refused:
    case True{}:
      {==}
    case False{}:
      Equal.trans(Bool, False{}, List.is_empty(&2, Up.Ask, Up.next.asks(W.next.plain(ledger, ups))), True{},
        Equal.sym(Bool, List.is_empty(&2, Up.Ask, Up.next.asks(W.next.plain(ledger, ups))), False{}, left),
        Equal.cong(List<&2, Up.Ask>, Bool, as => List.is_empty(&2, Up.Ask, as),
          Up.next.asks(W.next.plain(ledger, ups)), [], plain_answered(ledger, listing, replies, ups, eq)))

# LAW: a plain lock with a question left for a remote refuses
law plain_open:
  for w: W.World
  for plain: {W.args.upgrade(w) == False{} : Bool}
  for left: {List.is_empty(&2, Up.Ask, P.wants.up(w)) == False{} : Bool}
  {R.refuses(P.plan(w)) == True{} : Bool}

def plain_open(w, plain, left):
  match w:
    case W.World{W.Args{up, +only, +here}, +ledger, +listing, +replies, +ups}:
      match up:
        case True{}:
          Eq.bit.absurd2(&2, {R.refuses(P.plan(W.World{W.Args{True{}, only, here}, ledger, listing, replies,
            ups})) == True{} : Bool}, plain)
        case False{}:
          plain_open.at(R.refuses(P.plan.of(W.next.plain(ledger, ups), listing, replies)), ledger, listing,
            replies, ups, {==}, left)
