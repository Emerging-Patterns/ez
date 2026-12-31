# remove/run: the interpreter for `ez remove`. It reads the directory it runs
# in, ez.toml, `.gitignore` and the `.bend` files git lists into a World, with
# a pin for everything ez.toml asks for (relock/run.bend), then loops: it asks
# the planner (ws/rounds.bend) what the lock after the remove still needs,
# answers each question with the lock's interpreter (`Run.answer.all`), and
# adds the answers to the World, until nothing is left to ask and the lock
# lacks no package a git dependency brings (lock/along.bend). Then it runs
# the plan with the lock's effect runner (`Run.exec.plan`), which exits 1 with
# the reason when the plan refuses. It decides nothing; that it reads and
# executes faithfully is trusted in ez/app.bend.
# Trusted, not proved: in a workspace the plan is passed through
# `Fold.removed` (ws/folded.bend) before it is run, which takes a shared
# entry out when the plan leaves no ledger taking it.
import Base
import snap@1.7.0.0/main.bend as R
import ../io/file.bend as F
import ../lock/run.bend as Run
import ../lock/world.bend as W
import ../lock/plan.bend as P
import ../lock/along.bend as Al
import ../lock/book.bend as Book
import ../lock/lock.bend as L
import ../relock/run.bend as Pins
import ../hub/get.bend as Net
import ./plan.bend as RP
import ./relock.bend as RR
import ../ws/relock.bend as Rel
import ../ws/opened.bend as O
import ../ws/rounds.bend as Rd
import ../ws/run.bend as WsRun
import ../ws/folded.bend as Fold
import ../versions/said.bend as Said

# where the loop stands: the remove, and what is known of the packages that
# may come along with a git dependency
type At is Data:  # noqa: L001 carried between the IO driver's steps
  At{left: Rd.Left, known: Al.Known}

# the remove's end: its plan run, or the loop gone on with another World
def loop.end(
  mv: Al.Moved,
  +lib: String,
  +ws: Rel.Ws,
  +name: String,
  left: Rd.Left,
  pl: P.Plan,
  go: At -> IO(Unit)
) -> IO(Unit):
  match mv:
    case Al.Stays{}:
      do IO<Unit>:
        was : Maybe<&2, String> <- F.read(Said.path(ws))
        Run.exec.plan(lib, Fold.removed(ws, name, Said.removed(ws, left, F.text_of(was), pl)))
    case Al.Moves{world, known}:
      go(At{Rd.left.onto(left, world), known})

# the planner's step: its questions answered and the loop gone round again,
# or its plan, which is run once the lock lacks nothing it can take along
def loop.step(
  st: RR.Next,
  +lib: String,
  +line: Net.Line,
  +ws: Rel.Ws,
  +name: String,
  at: At,
  go: At -> IO(Unit)
) -> IO(Unit):
  match st:
    case RR.AskLock{asks}:
      At{left, known} = at
      do IO<Unit>:
        rs : List<&2, W.Reply> <- Run.answer.all(lib, line, asks)
        go(At{Rd.left.more(left, rs), known})
    case RR.Planned{+pl}:
      At{+left, known} = at
      do IO<Unit>:
        mv : Al.Moved <- Run.along.read(Rd.left.reads(left), lib, line, pl, known)
        loop.end(mv, lib, ws, name, left, pl, go)

# the planner's step where the loop stands
def at.step(+ws: Rel.Ws, at: At) -> RR.Next:
  At{left, _known} = at
  Rd.left.round.now(ws, left)

# the loop, under fuel. Every round adds an answer, since the lock never asks
# what the World answers already, so the fuel (`Run.rounds`) is only a guard.
def loop(  # noqa: L001 IO driver: the interpreter's loop
  fuel: Nat,
  +lib: String,
  +line: Net.Line,
  +ws: Rel.Ws,
  +name: String,
  +at: At
) -> IO(Unit):
  match fuel:
    case 0n:
      IO.die(Unit, 1, "ez: ez remove kept asking questions")
    case 1n+f:
      loop.step(at.step(ws, at), lib, line, ws, name, at, now => loop(f, lib, line, ws, name, now))

# the loop, from the World the remove reads, with the packages the lock being
# rewritten took along
def run.from(+lib: String, +line: Net.Line, +ws: Rel.Ws, +name: String, world: RR.World) -> IO(Unit):
  do IO<Unit>:
    was : Maybe<&2, String> <- F.read(Said.path(ws))
    +pool : List<&2, Al.Came> <- IO.pure(List<&2, Al.Came>, Al.held.text(F.text_of(was)))
    loop(Run.rounds(), lib, line, ws, name, At{Rd.left.along(Rd.left(ws, world), pool), Al.Known{pool, []}})

# `ez remove <name>`
def run(+name: String) -> IO(Unit):  # noqa: L001 IO entry of the command
  do IO<Unit>:
    +lib : String <- Run.bend.lib()
    +pwd : String <- R.exec(["pwd"])
    +led : Maybe<&2, Book.Book> <- WsRun.book.here()
    ig : Maybe<&2, String> <- F.read(RP.ignore.file())
    +ls : W.Listing <- Run.read.listing()
    +ws : Rel.Ws <- WsRun.relock.ws()
    +line : Net.Line <- Net.fetch.line()
    +pins : L.Pins <- Pins.pins(lib, line, String.trim(R.text(pwd)), ws, led, ls)
    run.from(lib, line, O.ws(ws, pins), name, RR.World{RP.World{name, O.own(led, pins), F.text_of(ig)},
      String.trim(R.text(pwd)), ls, []})
