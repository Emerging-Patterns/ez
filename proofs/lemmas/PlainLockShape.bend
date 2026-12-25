# what a plain lock decides on: a ledger, a refusal, questions, trees and what
# a person is told, and nothing written around the lock
import Base
import ../../src/ledger/manifest.bend as M
import ../../src/lock/book.bend as Book
import ../../src/lock/up.bend as Up
import ../../src/lock/open.bend as Open
import ../../src/lock/world.bend as W
import ../../laws/OpenAskResolved.bend as L1
import ../../laws/defs/LockInputs.bend as D1
import ../OpenAskResolved.bend as POpenAskResolved

# a decision with everything an upgrade writes around the lock taken out, and
# the ledger it reads as the one it leaves
def bare(+nx: Up.Next) -> Up.Next:
  Up.Next{Up.next.read(nx), Up.next.read(nx), Up.next.stop(nx), Up.next.asks(nx), Up.next.trees(nx), [],
    Up.next.says(nx), [], [], [], []}

# LAW: a ledger to lock has nothing around it
law ready_bare:
  for shut: Bool
  for +read: M.Read
  for says: List<&2, String>
  for trees: List<&2, Up.Laid>
  {bare(Open.ready(shut, read, says, trees)) == Open.ready(shut, read, says, trees) : Up.Next}

def ready_bare(shut, _read, _says, _trees):
  match shut:
    case True{}:
      {==}
    case False{}:
      {==}

# LAW: nor has one that waits for answers
law waits_bare:
  for asks: List<&2, Up.Ask>
  for +book: Book.Book
  for ds: List<&2, M.Dep>
  for ts: List<&2, M.Cli>
  for says: List<&2, String>
  for trees: List<&2, Up.Laid>
  {bare(Open.waits(asks, book, ds, ts, says, trees)) == Open.waits(asks, book, ds, ts, says, trees) : Up.Next}

def waits_bare(asks, book, ds, ts, says, trees):
  match asks:
    case []:
      +full = Open.with(book, ds, ts)
      ready_bare(Open.closed(Book.asked(full)), Book.read(full), says, trees)
    case _hd <> _tl:
      {==}

# LAW: nor has a refusal
law settled_bare:
  for none: Bool
  for +bad: String
  for found: Open.Found
  for +book: Book.Book
  {bare(Open.settled(none, bad, found, book)) == Open.settled(none, bad, found, book) : Up.Next}

def settled_bare(none, _bad, found, book):
  match none:
    case True{}:
      match found:
        case Open.Found{ds, ts, says, trees, asks, _why}:
          waits_bare(asks, book, ds, ts, says, trees)
    case False{}:
      {==}

# LAW: so resolving a ledger's asks puts nothing around the lock
law resolve_bare:
  for asks: M.Read
  for +book: Book.Book
  for +rs: List<&2, Up.Reply>
  {bare(Open.resolve(asks, book, rs)) == Open.resolve(asks, book, rs) : Up.Next}

def resolve_bare(asks, book, rs):
  match asks:
    case M.Bad{_why}:
      {==}
    case M.Good{M.Manifest{_n, _e, _b, +hub, _pa, _pv, ds, ts}}:
      +found = Open.deps.walk(ds, Book.dir(book), M.hub.or(hub), rs, Open.tools.walk(ts, Book.dir(book), rs))
      settled_bare(String.is_empty(Open.found.bad(found)), Open.found.bad(found), found, book)

# LAW: and neither does anything a plain lock decides
law next_bare:
  for shut: Bool
  for asks: M.Read
  for +book: Book.Book
  for +rs: List<&2, Up.Reply>
  {bare(Open.next.at(shut, asks, book, rs)) == Open.next.at(shut, asks, book, rs) : Up.Next}

def next_bare(shut, asks, book, rs):
  match shut:
    case True{}:
      {==}
    case False{}:
      resolve_bare(asks, book, rs)

# LAW: so over any World
law plain_bare:
  for ledger: Maybe<&2, Book.Book>
  for +ups: List<&2, Up.Reply>
  {bare(W.next.plain(ledger, ups)) == W.next.plain(ledger, ups) : Up.Next}

def plain_bare(ledger, ups):
  match ledger:
    case None{}:
      {==}
    case Some{+book}:
      +asks = Book.asked(book)
      next_bare(Open.closed(asks), asks, book, ups)

# LAW: with every ask answered, a plain lock is made from ez.toml as it reads
law plain_shut:
  for ledger: Maybe<&2, Book.Book>
  for +ups: List<&2, Up.Reply>
  for shut: {D1.shut(ledger) == True{} : Bool}
  {W.next.plain(ledger, ups) == Up.plain(W.parsed(ledger)) : Up.Next}

def plain_shut(ledger, ups, shut):
  match ledger:
    case None{}:
      {==}
    case Some{+book}:
      L1.closed_reads_as_is(book, ups, shut)
