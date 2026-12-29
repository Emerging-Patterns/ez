# remove/run: the interpreter for `ez remove`. It reads the directory it runs
# in, ez.toml, `.gitignore` and the `.bend` files git lists into a World, with
# a pin for everything ez.toml asks for (relock/run.bend), then loops: it asks
# the planner (remove/relock.bend) what the lock after the remove still needs,
# answers each question with the lock's interpreter (`Run.answer.all`), and
# adds the answers to the World, until nothing is left to ask. Then it runs
# the plan with the lock's effect runner (`Run.exec.plan`), which exits 1 with
# the reason when the plan refuses. It decides nothing; that it reads and
# executes faithfully is trusted in ez/app.bend.
import Base
import snap@1.7.0.0/main.bend as R
import ../io/file.bend as F
import ../lock/run.bend as Run
import ../lock/world.bend as W
import ../lock/book.bend as Book
import ../lock/lock.bend as L
import ../relock/run.bend as Pins
import ../hub/get.bend as Net
import ./plan.bend as RP
import ./relock.bend as RR
import ../ws/relock.bend as Rel
import ../ws/opened.bend as O
import ../ws/run.bend as WsRun
import ../versions/said.bend as Said

# the planner's step: its questions answered and the loop gone round again,
# or its plan run
def loop.step(
  st: RR.Next,
  +lib: String,
  line: Net.Line,
  +ws: Rel.Ws,
  +world: RR.World,
  go: RR.World -> IO(Unit)
) -> IO(Unit):
  match st:
    case RR.AskLock{asks}:
      do IO<Unit>:
        rs : List<&2, W.Reply> <- Run.answer.all(lib, line, asks)
        go(RR.more(world, rs))
    case RR.Planned{pl}:
      do IO<Unit>:
        was : Maybe<&2, String> <- F.read(Said.path(ws))
        Run.exec.plan(lib, Said.removed(ws, world, F.text_of(was), pl))

# the loop, under fuel. Every round adds an answer, since the lock never asks
# what the World answers already, so the fuel (`Run.rounds`) is only a guard.
def loop(  # noqa: L001 IO driver: the interpreter's loop
  fuel: Nat,
  +lib: String,
  +line: Net.Line,
  +ws: Rel.Ws,
  +world: RR.World
) -> IO(Unit):
  match fuel:
    case 0n:
      IO.die(Unit, 1, "ez: ez remove kept asking questions")
    case 1n+f:
      loop.step(Rel.remove.next(ws, world), lib, line, ws, world, w => loop(f, lib, line, ws, w))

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
    loop(Run.rounds(), lib, line, O.ws(ws, pins), RR.World{RP.World{name, O.own(led, pins), F.text_of(ig)},
      String.trim(R.text(pwd)), ls, []})
