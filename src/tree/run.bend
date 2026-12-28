# tree/run: the interpreter for `ez tree`. It reads the ledger as `ez doctor`
# reads it, ez.toml with the pins of its lock, or, at a workspace root, every
# member's joined; then the lock; then the files the planner (tree/plan.bend)
# asks for, from under BEND_LIB. When the planner says that one is not there,
# it runs `ez fetch`, which fills BEND_LIB from the lock or ends the command
# with why, and reads them again. Then it runs the plan with the lock's
# effect runner (`Run.exec.plan`), which prints each line, or exits 1 with
# the reason. It decides nothing; that it reads and executes faithfully is
# trusted in ez/app.bend.
import Base
import ../io/file.bend as F
import ../lock/run.bend as Run
import ../lock/book.bend as Book
import ../fetch/run.bend as FetchRun
import ../ws/run.bend as WsRun
import ../ws/doctor.bend as WsDoc
import ./world.bend as TW
import ./plan.bend as TP

# every file the planner asks for, read from under BEND_LIB
def read.all(+lib: String, asks: List<&2, TW.Ask>) -> IO(List<&2, TW.Seen>):
  match asks:
    case []:
      IO.pure(List<&2, TW.Seen>, [])
    case TW.Ask{+hash, +at} <> t:
      do IO<List<&2, TW.Seen>>:
        m : Maybe<&2, String> <- F.read(lib ++ "/" ++ hash ++ "/" ++ at)
        rest : List<&2, TW.Seen> <- read.all(lib, t)
        return TW.Seen{hash, m} <> rest

# why a workspace's ledgers do not join, "" when they do
def stop.of(back: WsDoc.Back) -> String:
  match back:
    case WsDoc.Alone{}:
      ""
    case WsDoc.Back{_book, _found, why}:
      why

# the World: the project as it was read, and the files the planner asks for
def world(  # noqa: L001 IO: reads the World (trusted in src/ez/app.bend)
  +lib: String,
  dd: WsDoc.Doctored,
  +lock: String
) -> IO(TW.World):
  WsDoc.Doctored{ledger, back} = dd
  do IO<TW.World>:
    fs : List<&2, TW.Seen> <- read.all(lib, TP.asks(lock))
    return TW.World{ledger, stop.of(back), lock, fs}

# the planner's step: its plan run, or the lock's packages fetched, the files
# read again and the plan over them run
def exec(  # noqa: L001 IO: runs the plan (trusted in src/ez/app.bend)
  st: TP.Step,
  +lib: String,
  dd: WsDoc.Doctored,
  lock: String
) -> IO(Unit):
  match st:
    case TP.Run{pl}:
      Run.exec.plan(lib, pl)
    case TP.Fetch{_pl}:
      do IO<Unit>:
        FetchRun.run()
        w : TW.World <- world(lib, dd, lock)
        Run.exec.plan(lib, TP.plan(w))

# `ez tree`: what the project depends on, printed
def run() -> IO(Unit):  # noqa: L001 IO entry of the command
  do IO<Unit>:
    +lib : String <- Run.bend.lib()
    own : Maybe<&2, Book.Book> <- WsRun.book.here()
    +dd : WsDoc.Doctored <- WsRun.doctor.ledger(own)
    +lk : Maybe<&2, String> <- F.read(TW.lockfile())
    w : TW.World <- world(lib, dd, F.text_of(lk))
    exec(TP.step(w), lib, dd, F.text_of(lk))
