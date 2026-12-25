# proofs of laws/UnreadLedgerNeverWritten.bend
import Base
import ../src/lock/plan.bend as P
import ../src/ledger/manifest.bend as M
import ../src/lock/world.bend as W
import ../src/lock/up.bend as Up
import ../src/lock/book.bend as Book
import ../src/lock/asks.bend as Asks
import ../src/lock/open.bend as Open
import ../src/add/world.bend as A
import ../src/add/plan.bend as AP
import ../src/add/hub.bend as H
import ../src/remove/plan.bend as RP
import ../laws/UnreadLedgerNeverWritten.bend as Laws

def Laws.read_refuses_a_problem(bad, ss, e):
  %e : {M.read.go(_, bad, ss) == M.Bad{bad} : M.Read}
  {==}

def Laws.render_of_unread_is_blank(_why):
  {==}

# LAW: a ledger whose text does not parse is read as its problem, with nothing
# to resolve, so a plain lock is made from the problem
law plain_unread:
  for +s: Book.Book
  for +us: List<&2, Up.Reply>
  for +why: String
  for +bad: {M.Bad{why} == M.parse(Book.text(s)) : M.Read}
  {W.next.plain(Some{s}, us) == Up.plain(M.Bad{why}) : Up.Next}

def plain_unread(s, us, why, bad):
  match s:
    case Book.Book{+text, +dir, +pn}:
      +book : Book.Book = Book.Book{text, dir, pn}
      +ask = Equal.cong(M.Read, M.Read, r => Book.filled(dir, r, pn), M.Bad{why}, M.parse(text), bad)
      +red = Equal.cong(M.Read, M.Read, r => Book.pinned(dir, r, pn), M.Bad{why}, M.parse(text), bad)
      %ask : {Open.next.at(Open.closed(_), _, book, us) == Up.plain(M.Bad{why}) : Up.Next}
      %red : {Up.plain(_) == Up.plain(M.Bad{why}) : Up.Next}
      {==}

# LAW: and read as its problem by every other command
law read_unread:
  for s: Book.Book
  for +why: String
  for bad: {M.Bad{why} == M.parse(Book.text(s)) : M.Read}
  {M.Bad{why} == Book.read(s) : M.Read}

def read_unread(s, why, bad):
  match s:
    case Book.Book{+text, +dir, +pn}:
      Equal.cong(M.Read, M.Read, r => Book.pinned(dir, r, pn), M.Bad{why}, M.parse(text), bad)

# The decision is rewritten to the one the problem gives, which stops.
def Laws.lock_refuses_unread(up, only, _here, s, listing, rs, us, why, bad):
  match up:
    case True{}:
      %read_unread(s, why, bad) : {P.refuses.doc(P.decide(W.inputs.of(Up.next(only, _, us), listing, rs)))
        == True{} : Bool}
      {==}
    case False{}:
      %Equal.sym(Up.Next, W.next.plain(Some{s}, us), Up.plain(M.Bad{why}), plain_unread(s, us, why, bad))
        : {P.refuses.doc(P.decide(W.inputs.of(_, listing, rs))) == True{} : Bool}
      {==}

# LAW: a ledger that does not parse refuses, whichever planner runs
law command_unread:
  for b: Bool
  for +a: A.Args
  for +here: String
  for +home: String
  for +s: Book.Book
  for +ignore: String
  for +rs: List<&2, Up.Reply>
  for +hs: List<&2, W.Reply>
  for why: String
  for bad: {M.Bad{why} == Book.read(s) : M.Read}
  {AP.refuses.plan(AP.command.of(b, A.World{a, here, home, Some{s}, ignore, rs, hs}))
    == True{} : Bool}

# The read is rewritten to the `Bad` the premise gives, which stops.
def command_unread(b, a, here, home, s, ignore, rs, hs, _why, bad):
  match b:
    case True{}:
      %bad : {AP.refuses.plan(H.plan.v(H.decide.read(_, A.World{a, here, home, Some{s},
        ignore, rs, hs}), A.World{a, here, home, Some{s}, ignore, rs, hs})) == True{} : Bool}
      {==}
    case False{}:
      %bad : {AP.refuses.plan(AP.plan.v(AP.decide.read(_, A.World{a, here, home, Some{s},
        ignore, rs, hs}), A.World{a, here, home, Some{s}, ignore, rs, hs})) == True{} : Bool}
      {==}

def Laws.add_refuses_unread(a, here, home, s, ignore, rs, hs, why, bad):
  command_unread(A.named(A.World{a, here, home, Some{s}, ignore, rs, hs}), a, here, home, s,
    ignore, rs, hs, why, bad)

# The read is rewritten to the `Bad` the premise gives, which refuses.
def Laws.remove_refuses_unread(name, s, ignore, _why, bad):
  %bad : {RP.refuses.plan(RP.plan.read(_, Asks.written(Some{s}), name, ignore)) == True{} : Bool}
  {==}
