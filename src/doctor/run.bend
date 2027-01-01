# doctor/run: the interpreter for `ez doctor`. It reads `$CC`, `$BEND_LIB`,
# ez.toml beside its lock, and the lock's text, into a World, then loops: it
# asks the planner (doctor/plan.bend) what is still open, answers each
# question, and adds the answers to the World, with what was worked out from
# each (doctor/kept.bend), until nothing is left to ask. Then it runs the
# planner's plan with the lock's effect runner (`Run.exec.plan`), which prints
# each line and exits 1 when the plan fails the command.
#
# A version question runs the program with `--version`, except bend, which
# is asked through run/bend since it has answered the question two ways over
# its versions. The library is listed with `ls`, the sources are read as
# `ez lock` reads them (`Run.read.sources`), and a package's tree is read
# from under BEND_LIB as `ez lock` reads one there (`Run.manifest.at`,
# `Run.disk.all`), and never fetched, and a name's file under `BEND_LIB/names` is read as it
# is. None of these writes anything, and the plan writes nothing either. It
# decides nothing; that it reads and executes faithfully is trusted in
# ez/app.bend.
import Base
import snap@1.7.0.0/main.bend as R
import ../run/bend.bend as Bend
import ../io/file.bend as F
import ../share/args.bend as Args
import ../lock/run.bend as Run
import ../lock/front.bend as Front
import ../lock/book.bend as Book
import ../lock/world.bend as W
import ../lock/lock.bend as L
import ./world.bend as DW
import ./plan.bend as DP
import ./kept.bend as Kept
import ../ws/run.bend as WsRun
import ../ws/doctor.bend as WsDoc
import ../versions/said.bend as Said

# how a program is asked for its version, once it is known whether this is
# bend. Everything else answers the flag.
def probe.ask(is_bend: Bool, name: String) -> IO(String):
  match is_bend:
    case True{}:
      Bend.version()
    case False{}:
      R.exec([name, "--version"])

# a tree under BEND_LIB, as it is: its manifest and every file it names, read
# from beside it. A file that is not there reads as "", which does not hash
# to its sum.
def tree.read(+dir: String, +manifest: String) -> IO(DW.Answer):
  do IO<DW.Answer>:
    ss : List<&2, String> <- Run.disk.all(dir, L.manifest.files(String.lines(manifest)))
    return DW.Laid{manifest, ss}

# a tree whose manifest was looked for; none there is none at all
def tree.seen(got: Maybe<&2, String>, +dir: String) -> IO(DW.Answer):
  match got:
    case Some{text}:
      tree.read(dir, text)
    case None{}:
      IO.pure(DW.Answer, DW.Away{})

# a package's tree under the library directory
def tree(  # noqa: L001 IO: answers the planner's questions (trusted in src/ez/app.bend)
  +lib: String,
  +hash: String
) -> IO(DW.Answer):
  do IO<DW.Answer>:
    m : Maybe<&2, String> <- Run.manifest.at(lib, hash)
    tree.seen(m, lib ++ "/" ++ hash)

# one question, answered. `lib` is the library directory the planner names,
# and `fronts` whether the sources are read no further than their headers.
def answer(  # noqa: L001 IO: answers the planner's questions (trusted in src/ez/app.bend)
  +lib: String,
  fronts: Bool,
  ask: DW.Ask
) -> IO(DW.Answer):
  match ask:
    case DW.Probe{+name}:
      do IO<DW.Answer>:
        +out : String <- probe.ask(String.eq(name, "bend"), name)
        return DW.Printed{R.ok(out), R.text(out)}
    case DW.Lib{dir}:
      do IO<DW.Answer>:
        +out : String <- R.exec(["ls", dir])
        return DW.Printed{R.ok(out), R.text(out)}
    case DW.Sources{}:
      do IO<DW.Answer>:
        l : W.Listing <- Run.read.sources(fronts)
        return DW.Listed{l}
    case DW.Tree{a}:
      tree(lib, W.ask.hash(a))
    case DW.Name{nv}:
      do IO<DW.Answer>:
        m : Maybe<&2, String> <- F.read(lib ++ "/names/" ++ nv)
        return DW.Held{m}

# every question, answered
def answer.all(+lib: String, +fronts: Bool, asks: List<&2, DW.Ask>) -> IO(List<&2, DW.Reply>):
  match asks:
    case []:
      IO.pure(List<&2, DW.Reply>, [])
    case +h <> t:
      do IO<List<&2, DW.Reply>>:
        a : DW.Answer <- answer(lib, fronts, h)
        rest : List<&2, DW.Reply> <- answer.all(lib, fronts, t)
        return DW.Reply{h, a} <> rest

# the planner's step: its questions answered and the loop gone round again,
# or its plan run
def loop.step(st: DP.Step, +lib: String, fronts: Bool, world: Kept.World, go: Kept.World -> IO(Unit)) -> IO(Unit):
  match st:
    case DP.Asking{asks}:
      do IO<Unit>:
        rs : List<&2, DW.Reply> <- answer.all(lib, fronts, asks)
        go(Kept.more(world, rs))
    case DP.Run{pl}:
      Run.exec.plan("", Said.doctored(world, pl))

# the rounds the loop may take. The lock check's trees follow the sources
# and each other, and the packages they reach are not known until BEND_LIB
# has answered, so this is a guard against a planner that keeps asking, not
# a limit on a project: running out of it dies loudly.
def rounds() -> Nat:  # noqa: L001 the IO loop's fuel
  100000n

# the loop, under fuel. Every round adds at least one answer, since the
# planner never asks what the World answers already, and the lock check asks
# about each package at most once.
def loop(  # noqa: L001 IO driver: the interpreter's loop
  fuel: Nat,
  +lib: String,
  +fronts: Bool,
  +back: WsDoc.Back,
  +world: Kept.World
) -> IO(Unit):
  match fuel:
    case 0n:
      IO.die(Unit, 1, "ez: ez doctor kept asking questions")
    case 1n+f:
      loop.step(Kept.step(back, world), lib, fronts, world, w => loop(f, lib, fronts, back, w))

# the lock's lines once nothing is left to ask, or the asks answered and the
# loop gone round again
def judge.step(
  asks: List<&2, DW.Ask>,
  +lib: String,
  world: Kept.World,
  go: Kept.World -> IO(List<&2, DP.Note>)
) -> IO(List<&2, DP.Note>):
  match asks:
    case []:
      IO.pure(List<&2, DP.Note>, Kept.lock.judged(world))
    case h <> t:
      do IO<List<&2, DP.Note>>:
        rs : List<&2, DW.Reply> <- answer.all(lib, False{}, h <> t)
        go(Kept.more(world, rs))

# `ez doctor`'s loop as far as its two lines about the lock, under fuel
def judge(fuel: Nat, +lib: String, +world: Kept.World) -> IO(List<&2, DP.Note>):  # noqa: L001 IO driver
  match fuel:
    case 0n:
      IO.die(List<&2, DP.Note>, 1, "ez: judging the lock kept asking questions")
    case 1n+f:
      judge.step(Kept.lock.wants(world), lib, world, w => judge(f, lib, w))

# a variable's text, "" when it is unset
def var(name: String) -> IO(String):  # noqa: L001 IO: reads an environment variable
  do IO<String>:
    r : Result<&1, &1, U32 & String, String> <- IO.get_env(name)
    return Args.text_of(r)

# the loop, on the ledger the doctor judges
def run.doctored(dd: WsDoc.Doctored, +fronts: Bool, +cc: String, +lib: String, lk: Maybe<&2, String>) -> IO(Unit):
  WsDoc.Doctored{led, back} = dd
  loop(rounds(), DP.lib.at(lib), fronts, back, Kept.start(DW.World{cc, lib, led, lk, []}))

# `ez doctor`: the toolchain and the project, reported on
def run() -> IO(Unit):  # noqa: L001 IO entry of the command
  do IO<Unit>:
    cc : String <- var("CC")
    +lib : String <- var("BEND_LIB")
    +own : Maybe<&2, Book.Book> <- WsRun.book.here()
    dd : WsDoc.Doctored <- WsRun.doctor.ledger(own)
    lk : Maybe<&2, String> <- F.read(DW.lockfile())
    run.doctored(dd, Front.enough(False{}, own), cc, lib, lk)
