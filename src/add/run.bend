# add/run: the interpreter for `ez add`. It reads the directory it runs in,
# HOME, ez.toml, `.gitignore` and the `.bend` files git lists into a World,
# with a pin for everything ez.toml asks for (relock/run.bend), then loops: it
# asks the planner (ws/rounds.bend) what is still open, answers each question
# with the lock's interpreter (`Run.answer.ups`: what git prints for tags,
# HEAD or a ref, and a checkout at a rev with its NAR hash and every file's
# text; `Run.answer.all`: for a hub package's name, what the hub says the name
# names, and the package's manifest and files, and for the lock that follows
# the add, each package and name it reads, as `ez lock` answers them), and
# goes on from where they leave the add, until nothing is left to ask. Then it
# runs the planner's plan with the lock's effect runner (`Run.exec.plan`),
# which exits 1 with the reason when the plan refuses. It decides nothing; that it
# reads and executes faithfully is trusted in ez/app.bend.
import Base
import snap@1.6.0.0/main.bend as R
import ../io/file.bend as F
import ../lock/run.bend as Run
import ../lock/up.bend as Up
import ../lock/world.bend as W
import ../lock/book.bend as Book
import ../lock/lock.bend as L
import ../relock/run.bend as Pins
import ../hub/get.bend as Net
import ./world.bend as A
import ../ws/run.bend as WsRun
import ./relock.bend as AR
import ../ws/relock.bend as Rel
import ../ws/rounds.bend as Rd
import ../ws/opened.bend as O

# the planner's step: its questions answered and the loop gone round again,
# or its plan run
def loop.step(
  st: AR.Next,
  +lib: String,
  line: Net.Line,
  ws: Rel.Ws,
  at: Rd.At,
  go: Rd.At -> IO(Unit)
) -> IO(Unit):
  match st:
    case AR.AskGit{asks}:
      do IO<Unit>:
        rs : List<&2, Up.Reply> <- Run.answer.ups(lib, line, asks)
        go(Rd.more.git(ws, at, rs))
    case AR.AskHub{asks}:
      do IO<Unit>:
        rs : List<&2, W.Reply> <- Run.answer.all(lib, line, asks)
        go(Rd.more.hub(ws, at, rs))
    case AR.AskLock{asks}:
      do IO<Unit>:
        rs : List<&2, W.Reply> <- Run.answer.all(lib, line, asks)
        go(Rd.more.lock(at, rs))
    case AR.Planned{pl}:
      Run.exec.plan(lib, pl)

# the rounds the loop may take. The add asks at most three rounds for a git
# target and two for a name; the lock after it asks a round per level of the
# import graph, as `ez lock` does (`Run.rounds`). This is only a guard against
# a planner that keeps asking, and running out of it dies loudly.
def rounds() -> Nat:  # noqa: L001 the IO loop's fuel
  100000n

# the loop, under fuel. Every round adds an answer, since the planner never
# asks what the World answers already, so the fuel is only a guard.
def loop(  # noqa: L001 IO driver: the interpreter's loop
  fuel: Nat,
  +lib: String,
  +line: Net.Line,
  +ws: Rel.Ws,
  +at: Rd.At
) -> IO(Unit):
  match fuel:
    case 0n:
      IO.die(Unit, 1, "ez: ez add kept asking questions")
    case 1n+f:
      loop.step(Rd.round(ws, at), lib, line, ws, at, now => loop(f, lib, line, ws, now))

# `ez add <target> [ref] [entry.bend] [--rename NAME]`
def run(  # noqa: L001 IO entry of the command
  +target: String,
  +ref: String,
  +entry: String,
  +rename: String
) -> IO(Unit):
  do IO<Unit>:
    +lib : String <- Run.bend.lib()
    +pwd : String <- R.exec(["pwd"])
    h : Result<&1, &1, U32 & String, String> <- IO.get_env("HOME")
    +home : String <- IO.pure(String, Run.env.text(h))
    +led : Maybe<&2, Book.Book> <- WsRun.book.here()
    ig : Maybe<&2, String> <- F.read(A.ignore.file())
    +ls : W.Listing <- Run.read.listing()
    +ws : Rel.Ws <- WsRun.relock.ws()
    +line : Net.Line <- Net.fetch.line()
    +pins : L.Pins <- Pins.pins(lib, line, String.trim(R.text(pwd)), ws, led, ls)
    +all : Rel.Ws <- IO.pure(Rel.Ws, O.ws(ws, pins))
    loop(rounds(), lib, line, all, Rd.settle(all, AR.World{A.World{A.Args{target, O.ref(all, home, target, ref), entry,
      rename}, String.trim(R.text(pwd)), home, O.own(led, pins), F.text_of(ig), [], []}, ls, []}))
