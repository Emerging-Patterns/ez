# relock/run: the interpreter for the pins `ez add` and `ez remove` need
# before they run (ws/opened.bend). It asks the planner what is still open,
# answers each question with the lock's interpreter (`Run.answer.queries`),
# with a relative path taken from where the lock is, and goes round until
# every ask has a pin, or one cannot be resolved, which ends the command. It
# decides nothing; that it reads faithfully is trusted in ez/app.bend.
import Base
import ../lock/book.bend as Book
import ../lock/lock.bend as L
import ../lock/plan.bend as Plan
import ../lock/run.bend as Run
import ../lock/up.bend as Up
import ../lock/world.bend as W
import ../hub/get.bend as Net
import ../ws/opened.bend as O
import ../ws/relock.bend as Rel

# the planner's step: its questions answered and the loop gone round again, the
# pins, or the reason there are none
def loop.step(
  op: O.Opened,
  +lib: String,
  line: Net.Line,
  +at: String,
  go: List<&2, Up.Reply> -> IO(L.Pins)
) -> IO(L.Pins):
  match op:
    case O.Pinned{pins, says}:
      do IO<L.Pins>:
        Run.exec.all(lib, says)
        return pins
    case O.More{asks}:
      do IO<L.Pins>:
        rs : List<&2, Up.Reply> <- Run.answer.queries(lib, line, Plan.queries(at, asks))
        go(rs)
    case O.Stop{why}:
      IO.die(L.Pins, 1, why)

# the loop, under fuel. Every round adds an answer, since the planner never
# asks what was answered, so the fuel (`Run.rounds`) is only a guard.
def loop(  # noqa: L001 IO driver: the interpreter's loop
  fuel: Nat,
  +lib: String,
  +line: Net.Line,
  +at: String,
  +book: Book.Book,
  +lock: L.Pins,
  +rs: List<&2, Up.Reply>
) -> IO(L.Pins):
  match fuel:
    case 0n:
      IO.die(L.Pins, 1, "ez: ez.toml's pins kept asking questions")
    case 1n+f:
      loop.step(O.of(book, lock, rs), lib, line, at,
        more => loop(f, lib, line, at, book, lock, List.append(&2, Up.Reply, more, rs)))

# the pins of a ledger, when there is one
def pins.book(
  led: Maybe<&2, Book.Book>,
  +lib: String,
  line: Net.Line,
  +at: String,
  lock: L.Pins,
  rs: List<&2, Up.Reply>
) -> IO(L.Pins):
  match led:
    case None{}:
      IO.pure(L.Pins, lock)
    case Some{book}:
      loop(Run.rounds(), lib, line, at, book, lock, rs)

# the pins for a command run in `here`, where ez.toml is `own` and git lists
# `ls`
def pins(  # noqa: L001 IO: answers the planner's questions (trusted in src/ez/app.bend)
  +lib: String,
  line: Net.Line,
  +here: String,
  +ws: Rel.Ws,
  +own: Maybe<&2, Book.Book>,
  ls: W.Listing
) -> IO(L.Pins):
  pins.book(O.book(ws, own), lib, line, O.home(ws, here), O.lock(ws, own), O.seeds(O.listing(ws, ls)))
