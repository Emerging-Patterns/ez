# fetch/run: the interpreter for `ez fetch`. It reads whether there is an
# ez.toml and the lock's text into a World, with the directory they are in,
# then loops: it asks the planner (fetch/plan.bend) what is still open,
# answers each question, and adds the answers to the World, until nothing is
# left to ask. Then it runs the planner's plan with the lock's effect runner
# (`Run.exec.plan`), which lays each tree and exits 1 with the reason when
# the plan refuses. A tree under BEND_LIB is read here as the lock reads one
# (`Run.answer.lib`), a hub package is fetched as the lock fetches one
# (`Run.answer`), and a checkout is made as `ez add` makes one
# (`Run.answer.up` of `Up.Clone`), in a scratch directory outside the project
# and BEND_LIB that is removed whether or not the clone worked. A name's file
# under `BEND_LIB/names` is read as it is. So nothing is
# written while the questions are answered, and a refused fetch leaves
# BEND_LIB as it found it. It decides nothing; that it reads and executes
# faithfully is trusted in ez/app.bend.
import Base
import snap@1.7.0.0/main.bend as R
import ../io/file.bend as F
import ../lock/run.bend as Run
import ../hub/get.bend as Net
import ../lock/world.bend as W
import ../lock/up.bend as Up
import ./world.bend as FW
import ./plan.bend as FP

# a tree's manifest, when there is one: the tree as it names it, and
# otherwise a miss
def laid.seen(got: Maybe<&2, String>, +dir: String) -> IO(W.Answer):
  match got:
    case None{}:
      IO.pure(W.Answer, W.Miss{"ez: " ++ dir ++ " is not there"})
    case Some{text}:
      Run.answer.lib(dir, text)

# the tree under BEND_LIB for a hash, as its manifest names it, or a miss
# when there is none
def laid(  # noqa: L001 IO: answers the planner's questions (trusted in src/ez/app.bend)
  +lib: String,
  +hash: String
) -> IO(W.Answer):
  do IO<W.Answer>:
    m : Maybe<&2, String> <- Run.manifest.at(lib, hash)
    laid.seen(m, lib ++ "/" ++ hash)

# a package's answer, as this planner reads it
def answer.read(a: IO(W.Answer)) -> IO(FW.Answer):
  do IO<FW.Answer>:
    x : W.Answer <- a
    return FW.Read{x}

# a checkout's
def answer.said(a: IO(Up.Answer)) -> IO(FW.Answer):
  do IO<FW.Answer>:
    x : Up.Answer <- a
    return FW.Said{x}

# a name's file, as it is
def answer.held(+at: String) -> IO(FW.Answer):
  do IO<FW.Answer>:
    m : Maybe<&2, String> <- F.read(at)
    return FW.Held{m}

# the files git lists that a member's package may hold
def answer.seen() -> IO(FW.Answer):
  do IO<FW.Answer>:
    l : W.Listing <- Run.read.packaged()
    return FW.Seen{l}

# one question, answered in the lock interpreter's two steps: what the hub is
# asked for is put on its way, and then waited for
def answer(  # noqa: L001 IO: answers the planner's questions (trusted in src/ez/app.bend)
  +lib: String,
  +line: Net.Line,
  ask: FW.Ask
) -> IO(IO(FW.Answer)):
  match ask:
    case FW.Laid{hash}:
      IO.pure(IO(FW.Answer), answer.read(laid(lib, hash)))
    case FW.Git{_hash, q}:
      do IO<IO(FW.Answer)>:
        a : IO(Up.Answer) <- Run.answer.up(lib, line, q)
        return answer.said(a)
    case FW.Hub{q}:
      do IO<IO(FW.Answer)>:
        a : IO(W.Answer) <- Run.answer(lib, line, q)
        return answer.read(a)
    case FW.Named{nv}:
      IO.pure(IO(FW.Answer), answer.held(lib ++ "/names/" ++ nv))
    case FW.Tree{_hash, _entry}:
      IO.pure(IO(FW.Answer), answer.seen())

# a question's answer, then the rest's
def reply.then(+ask: FW.Ask, a: IO(FW.Answer), rest: IO(List<&2, FW.Reply>)) -> IO(List<&2, FW.Reply>):
  do IO<List<&2, FW.Reply>>:
    x : FW.Answer <- a
    xs : List<&2, FW.Reply> <- rest
    return FW.Reply{ask, x} <> xs

# every question on its way, and then every answer
def answer.each(+lib: String, +line: Net.Line, asks: List<&2, FW.Ask>) -> IO(IO(List<&2, FW.Reply>)):
  match asks:
    case []:
      IO.pure(IO(List<&2, FW.Reply>), IO.pure(List<&2, FW.Reply>, []))
    case +h <> t:
      do IO<IO(List<&2, FW.Reply>)>:
        a : IO(FW.Answer) <- answer(lib, line, h)
        rest : IO(List<&2, FW.Reply>) <- answer.each(lib, line, t)
        return reply.then(h, a, rest)

# every question, answered
def answer.all(+lib: String, +line: Net.Line, asks: List<&2, FW.Ask>) -> IO(List<&2, FW.Reply>):
  do IO<List<&2, FW.Reply>>:
    go : IO(List<&2, FW.Reply>) <- answer.each(lib, line, asks)
    go

# the planner's step: its questions answered and the loop gone round again,
# or its plan run
def loop.step(st: FP.Step, +lib: String, +line: Net.Line, world: FW.World, go: FW.World -> IO(Unit)) -> IO(Unit):
  match st:
    case FP.Asking{asks}:
      do IO<Unit>:
        rs : List<&2, FW.Reply> <- answer.all(lib, line, asks)
        go(FW.more(world, rs))
    case FP.Run{pl}:
      Run.exec.plan(lib, pl)

# the rounds the loop may take. A package asks at most twice, for its tree
# under BEND_LIB and for its fetch, and a round asks for every package at
# once, so this is only a guard against a planner that keeps asking, and
# running out of it dies loudly.
def rounds() -> Nat:  # noqa: L001 the IO loop's fuel
  10n

# the loop, under fuel. A package asks at most twice, for its tree under
# BEND_LIB and for its fetch, and every round answers what it asked, so the
# fuel is only a guard.
def loop(  # noqa: L001 IO driver: the interpreter's loop
  fuel: Nat,
  +lib: String,
  +line: Net.Line,
  +world: FW.World
) -> IO(Unit):
  match fuel:
    case 0n:
      IO.die(Unit, 1, "ez: ez fetch kept asking questions")
    case 1n+f:
      loop.step(FP.step(world), lib, line, world, w => loop(f, lib, line, w))

# a file of the project, read
def at(+here: String, +file: String) -> String:  # noqa: L001 the IO driver's read path
  here ++ "/" ++ file

# BEND_LIB `lib` filled from the lock of the project in `here`, which is
# where every relative path in the lock is read from. `ez tool` fills a
# tool's cache from its checkout's lock this way.
def fill(+here: String, +lib: String) -> IO(Unit):  # noqa: L001 IO entry of the command
  do IO<Unit>:
    led : Maybe<&2, String> <- F.read(at(here, FW.toml()))
    lk : Maybe<&2, String> <- F.read(at(here, FW.lockfile()))
    line : Net.Line <- Net.fetch.line()
    loop(rounds(), lib, line, FW.World{here, Maybe.is_some(&2, String, led), lk, []})

# `ez fetch`: BEND_LIB filled from the lock of the project ez runs in
def run() -> IO(Unit):  # noqa: L001 IO entry of the command
  do IO<Unit>:
    lib : String <- Run.bend.lib()
    +pwd : String <- R.exec(["pwd"])
    fill(String.trim(R.text(pwd)), lib)
