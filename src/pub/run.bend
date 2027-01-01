# pub/run: the interpreter for `ez publish`. It reads the directory the
# project is in, and ez.toml beside its lock, into a World, then loops: it asks the
# planner (pub/plan.bend) what is still open, answers each question, and adds
# the answers to the World, until nothing is left to ask. Then it runs the
# planner's plan with the lock's effect runner (`Run.exec.plan`), which prints
# what a publish that agreed says, or exits 1 with the reason.
#
# What git says of the project and a file's text are answered as the tool
# commands answer them (`ToolRun.answer`). What git tracks is `git ls-files
# -v` in the project, with paths written as they are rather than quoted. The
# upload is `bend <entry> --publish`, followed by the `<name>@<version>` the
# planner put in the question when the ledger names one, with the project's
# packages on BEND_LIB, the way every other `bend` ez starts has them; the
# planner asks for it last, once every other check has passed. Just before it
# runs, the line the question carries, the hub description, goes to stderr,
# where bend's own notices go, so stdout stays the hash and the import line.
# What `ez doctor` says of the lock is its own loop (`DoctorRun.judge`), over
# the root as it is read for the command, asking no network.
# Before that, the lock is read as a file, and a url under the hub is asked
# for with the lock's own GET (`Web.get`), whose answer is a status line and
# the text: whether the hub answered 200, and the body or why not.
# It decides nothing; that it reads and executes faithfully is trusted in
# ez/app.bend.
# Trusted, not proved: the ledger publish reads in a workspace is the one with
# each shared section written out (`Fold.seen`, ws/folded.bend).
import Base
import snap@1.7.0.0/main.bend as R
import ../io/file.bend as F
import ../lock/run.bend as Run
import ../lock/book.bend as Book
import ../tool/run.bend as ToolRun
import ../tool/world.bend as TW
import ../hub/get.bend as Net
import ../share/env.bend as Env
import ./world.bend as PW
import ../doctor/world.bend as DW
import ../doctor/plan.bend as DP
import ../doctor/kept.bend as Kept
import ../doctor/run.bend as DoctorRun
import ../ws/doctor.bend as WsDoc
import ../ws/joint.bend as J
import ../lock/world.bend as LW
import ./plan.bend as PP
import ../ws/run.bend as WsRun
import ../ws/relock.bend as Rel
import ../ws/folded.bend as Fold

# what a program printed, and whether it exited 0
def ran(+out: String) -> PW.Answer:  # noqa: L001 reads snap's exec output, which no law can import
  PW.Ran{R.ok(out), R.text(out)}

# the rounds the loop may take. The walk asks for one file a round and cannot
# know how many the package holds until it has read them, so this is a guard
# against a planner that keeps asking, not a limit on a package: running out
# of it dies loudly.
def rounds() -> Nat:  # noqa: L001 the IO loop's fuel
  100000n

# the lines `ez doctor` has for a lock, over what it would read at the root
def judge.on(
  dd: WsDoc.Doctored,
  +lib: String,
  lk: Maybe<&2, String>,
  listing: LW.Listing
) -> IO(List<&2, DP.Note>):
  WsDoc.Doctored{led, back} = dd
  do IO<List<&2, DP.Note>>:
    ns : List<&2, DP.Note> <- DoctorRun.judge(rounds(), DP.lib.at(lib), Kept.start(
      DW.World{"", DP.lib.at(lib), led, lk, [DW.Reply{DW.Sources{}, DW.Listed{listing}}]}))
    return List.append(&2, DP.Note, ns, WsDoc.refused(back))

# in a member the root was read already (`Rel.Ws`); elsewhere the directory
# is the root, and is read as `ez doctor` reads it
def judge.at(ws: Rel.Ws, +lib: String, +lk: Maybe<&2, String>) -> IO(List<&2, DP.Note>):
  match ws:
    case Rel.Own{}:
      do IO<List<&2, DP.Note>>:
        +own : Maybe<&2, Book.Book> <- WsRun.book.here()
        dd : WsDoc.Doctored <- WsRun.doctor.ledger(own)
        ls : LW.Listing <- Run.read.sources(False{})
        judge.on(dd, lib, lk, ls)
    case Rel.Inside{root}:
      Rel.Rooted{_at, _rel, +book, +found, +listing, _lock} = root
      judge.on(WsDoc.joint(J.joint(book, found, J.files(listing)), book, found), lib, lk,
        listing)

# one question, answered
def answer(  # noqa: L001 IO: answers the planner's questions (trusted in src/ez/app.bend)
  +lib: String,
  +ws: Rel.Ws,
  ask: PW.Ask
) -> IO(PW.Answer):
  match ask:
    case PW.ToolAsk{q}:
      do IO<PW.Answer>:
        a : TW.Answer <- ToolRun.answer(q)
        return PW.Told{a}
    case PW.Tracked{}:
      do IO<PW.Answer>:
        +out : String <- R.exec(["git", "-c", "core.quotePath=false", "ls-files", "-v"])
        return ran(out)
    case PW.Upload{+entry, +named, says}:
      do IO<PW.Answer>:
        IO.print_err(says)
        +out : String <- R.exec(Env.line(lib, PP.upload.line(entry, named)))
        return ran(out)
    case PW.Lock{}:
      do IO<PW.Answer>:
        at : String <- WsRun.lock.path()
        m : Maybe<&2, String> <- F.read(at)
        return PW.Told{TW.Plain{m}}
    case PW.Hub{+url}:
      do IO<PW.Answer>:
        +out : String <- Net.get(url)
        return ran(out)
    case PW.Judged{}:
      do IO<PW.Answer>:
        at : String <- WsRun.lock.path()
        lk : Maybe<&2, String> <- F.read(at)
        ns : List<&2, DP.Note> <- judge.at(ws, lib, lk)
        return PW.Unfit{Kept.lines.wrong(ns)}

# every question, answered
def answer.all(+lib: String, +ws: Rel.Ws, asks: List<&2, PW.Ask>) -> IO(List<&2, PW.Reply>):
  match asks:
    case []:
      IO.pure(List<&2, PW.Reply>, [])
    case +h <> t:
      do IO<List<&2, PW.Reply>>:
        a : PW.Answer <- answer(lib, ws, h)
        rest : List<&2, PW.Reply> <- answer.all(lib, ws, t)
        return PW.Reply{h, a} <> rest

# the planner's step: its questions answered and the loop gone round again,
# or its plan run
def loop.step(
  st: PP.Step,
  +lib: String,
  +ws: Rel.Ws,
  world: PW.World,
  go: PW.World -> IO(Unit)
) -> IO(Unit):
  match st:
    case PP.Asking{asks}:
      do IO<Unit>:
        rs : List<&2, PW.Reply> <- answer.all(lib, ws, asks)
        go(PW.more(world, rs))
    case PP.Run{pl}:
      Run.exec.plan(lib, pl)

# the loop, under fuel. The walk asks for one file a round, so the fuel is a
# guard against a planner that keeps asking, not a limit on a package.
def loop(  # noqa: L001 IO driver: the interpreter's loop
  fuel: Nat,
  +lib: String,
  +ws: Rel.Ws,
  +world: PW.World
) -> IO(Unit):
  match fuel:
    case 0n:
      IO.die(Unit, 1, "ez: ez publish kept asking questions")
    case 1n+f:
      loop.step(PP.step(world), lib, ws, world, w => loop(f, lib, ws, w))

# `ez publish`: the package the project's ledger names, checked, sent, and
# the hash bend answered checked against ez's own
def run(+version: Maybe<&2, String>) -> IO(Unit):  # noqa: L001 IO entry of the command
  do IO<Unit>:
    lib : String <- Env.lib()
    +pwd : String <- R.exec(["pwd"])
    led : Maybe<&2, Book.Book> <- WsRun.book.here()
    +ws : Rel.Ws <- WsRun.relock.ws()
    loop(rounds(), lib, ws, PW.World{String.trim(R.text(pwd)), Fold.seen(ws, led), [], version})
