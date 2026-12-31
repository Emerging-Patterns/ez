# tool/run: the interpreter for `ez tool run`, `install`, `upgrade` and
# `sync`. It reads the directory it runs in, the variables, the bend on the
# PATH, and the project's ez.toml and ez.lock.toml, or the workspace's
# (ws/tools.bend), into a World, then loops:
# it asks the planner (tool/plan.bend) what is still open, answers each
# question by IO, and adds the answers to the World, until nothing is left
# to ask. Then it runs the plan: the checkout laid, the binary built or
# reused, then the program started or the link written, and the plan's end.
# A git question is the lock interpreter's to answer (`Run.answer.ups`), a
# file is written by its `Run.write`, and the command exits with the status
# the planner gives the plan's end and the program's (`TP.code`), through
# `Run.end.at`. It decides nothing; that it reads and executes faithfully is
# trusted in ez/app.bend.
#
# What it asks and builds on the way is captured, and a build's output is
# shown on stderr only when the build fails. The program alone is started on
# ez's own stdin, stdout and stderr (`Pass.run`), as `cargo run` hands the
# terminal to the program once the build is done.
#
# `sync` asks the planner which pins to install (`TP.sync`) and installs
# each in turn as `ez tool install <name>` would.
#
# A target that is a hub package's `<name>@<version>` has a lock made for it
# first, by the lock's own loop, or read from the cache where the last one was
# written (tool/named.bend). The rest is the same loop, on that lock.
import Base
import snap@1.7.0.0/main.bend as R
import ../io/file.bend as F
import ../hub/get.bend as Net
import ../lock/run.bend as Run
import ../lock/plan.bend as LP
import ../lock/up.bend as Up
import ../ws/up.bend as WsUp
import ../ws/run.bend as WsRun
import ../ws/tools.bend as WsTools
import ../relock/relock.bend as Relock
import ../git/git.bend as Git
import ../fetch/run.bend as FetchRun
import ../pkg/path.bend as P
import ../run/bend.bend as Bend
import ../share/cap.bend as Cap
import ../share/capped.bend as Capped
import ../share/say.bend as Say
import ../share/spin.bend as Spin
import ../share/pass.bend as Pass
import ./world.bend as TW
import ./plan.bend as TP
import ./named.bend as Named

# ---------------------------------------------------------------------------
# answering

# the first line, or nothing
def line0(ls: List<&2, String>) -> String:  # noqa: L001 reads bend's banner for the IO driver
  match ls:
    case []:
      ""
    case h <> _t:
      h

# git can write a `warning:` line to stderr and still exit 0, and snap
# answers stdout and stderr together (SNAP-ANS-4), so an answer is read by the
# shape of the line it wants, never by where that line stands.

# the line found, or the walk gone on past a line of another shape
def said.next(hit: Bool, +found: String, go: Unit -> String) -> String:
  match hit:
    case True{}:
      found
    case False{}:
      go(Unit{})

# the first line that is a commit, or ""
def said.rev(ls: List<&2, String>) -> String:
  match ls:
    case []:
      ""
    case +h <> t:
      said.next(Git.is_rev(h), h, _u => said.rev(t))

# a line that is an absolute path, as `rev-parse --show-toplevel` prints one
def line.abs(+line: String) -> Bool:
  String.starts_with(line, "/")

# the first line that is an absolute path, or ""
def said.abs(ls: List<&2, String>) -> String:
  match ls:
    case []:
      ""
    case +h <> t:
      said.next(line.abs(h), h, _u => said.abs(t))

# what a command that succeeded answered, read only then; "" when it failed
def said.when(ok: Bool, read: Unit -> String) -> String:
  match ok:
    case True{}:
      read(Unit{})
    case False{}:
      ""

# the commit `git rev-parse HEAD` answered, or "" when it failed
def said.head(+out: String) -> String:
  said.when(R.ok(out), _u => said.rev(String.lines(R.text(out))))

# the top `git rev-parse --show-toplevel` answered, or "" when it failed
def said.top(+out: String) -> String:
  said.when(R.ok(out), _u => said.abs(String.lines(R.text(out))))

# what git says of a path that has a real path: the top of its checkout,
# HEAD, and what `git status` names, untracked files included whatever the
# repository's own settings hide
def located(  # noqa: L001 IO: answers the planner's questions (trusted in src/ez/app.bend)
  +abs: String
) -> IO(TW.Answer):
  do IO<TW.Answer>:
    +top : String <- R.exec(["git", "-C", abs, "rev-parse", "--show-toplevel"])
    +head : String <- R.exec(["git", "-C", abs, "rev-parse", "HEAD"])
    +st : String <- R.exec(["git", "-C", abs, "status", "--porcelain",
      "--untracked-files=normal"])
    return TW.Located{abs, said.top(top), said.head(head), R.ok(st),
      String.trim(R.text(st))}

# a path that has a real path, or why it has none
def locate.real(ok: Bool, +path: String, +text: String) -> IO(TW.Answer):
  match ok:
    case False{}:
      IO.pure(TW.Answer, TW.Miss{"ez: " ++ path ++ ": " ++ String.trim(text)})
    case True{}:
      located(String.trim(text))

# a local path, made real, and what git says of it
def locate(  # noqa: L001 IO: answers the planner's questions (trusted in src/ez/app.bend)
  +path: String
) -> IO(TW.Answer):
  do IO<TW.Answer>:
    +out : String <- R.exec(["realpath", path])
    locate.real(R.ok(out), path, R.text(out))

# one question answered
def answer(ask: TW.Ask) -> IO(TW.Answer):  # noqa: L001 IO: answers the planner's questions (trusted in src/ez/app.bend)
  match ask:
    case TW.Read{path}:
      do IO<TW.Answer>:
        m : Maybe<&2, String> <- F.read(path)
        return TW.Plain{m}
    case TW.Exec{path}:
      do IO<TW.Answer>:
        +out : String <- R.exec(["test", "-x", path])
        return TW.Is{R.ok(out)}
    case TW.Locate{path}:
      locate(path)

# every question answered
def answer.all(asks: List<&2, TW.Ask>) -> IO(List<&2, TW.Reply>):
  match asks:
    case []:
      IO.pure(List<&2, TW.Reply>, [])
    case +h <> t:
      do IO<List<&2, TW.Reply>>:
        a : TW.Answer <- answer(h)
        rest : List<&2, TW.Reply> <- answer.all(t)
        return TW.Reply{h, a} <> rest

# ---------------------------------------------------------------------------
# executing

# a checkout laid: whatever was there removed, then every file, the record
# last
def exec.lay(layout: TP.Lay) -> IO(Unit):
  match layout:
    case TP.Still{}:
      IO.pure(Unit, Unit{})
    case TP.Lay{dir, ws}:
      do IO<Unit>:
        _rm : String <- R.exec(["rm", "-rf", dir])
        Run.exec.all("", ws)

# a build's output, shown on stderr when it failed, since stdout is the
# program's, as cargo keeps its own words off it
def compile.said(ok: Bool, +why: String, +text: String) -> IO(Unit):
  match ok:
    case True{}:
      IO.pure(Unit, Unit{})
    case False{}:
      do IO<Unit>:
        IO.print_err(String.trim_end(why ++ text))
        IO.die(Unit, 1, "")

# `bend <file> -o <out>` under the memory cap, with the checkout's library
def compile(  # noqa: L001 IO: runs the plan (trusted in src/ez/app.bend)
  +lib: String,
  +file: String,
  +out: String
) -> IO(Unit):
  do IO<Unit>:
    +on : Bool <- Cap.ok()
    Cap.warn.err(on)
    +g : String <- Cap.gb()
    _mk : String <- R.exec(["mkdir", "-p", P.dir(out)])
    +bin : String <- R.exec(Capped.argv(on, g, lib, ["bend", file, "-o", out]))
    compile.said(R.ok(bin), Capped.why(bin, g), R.text(bin))

# the library a build reads: an ez project's lock fetched into it as `ez
# fetch` fetches one, with every relative path in it read from the
# checkout; a plain repository's made, for bend to fetch its hub imports into
def exec.lib(fetch: Bool, +top: String, +lib: String) -> IO(Unit):
  match fetch:
    case True{}:
      FetchRun.fill(top, lib)
    case False{}:
      do IO<Unit>:
        _mk : String <- R.exec(["mkdir", "-p", lib])
        return Unit{}

# the binary: its library filled, the file built, the record written; or the
# one there reused
def exec.make(making: TP.Make) -> IO(Unit):
  match making:
    case TP.Skip{}:
      IO.pure(Unit, Unit{})
    case TP.Reuse{name}:
      IO.print_err(Say.reused(name))
    case TP.Make{+top, +lib, fetch, file, out, at, key, +name}:
      do IO<Unit>:
        exec.lib(fetch, top, lib)
        +s : Say.Spin <- Spin.hold(Say.building(name))
        compile(lib, file, out)
        Spin.done(s)
        Run.write(at, key)

# the lines a person is told, each on stderr
def tell(ls: List<&2, String>) -> IO(Unit):  # noqa: L001 IO: runs the plan (trusted in src/ez/app.bend)
  match ls:
    case []:
      IO.pure(Unit, Unit{})
    case h <> t:
      do IO<Unit>:
        IO.print_err(h)
        tell(t)

def link.after(ok: Bool, +at: String, +text: String, says: List<&2, String>) -> IO(Unit):
  match ok:
    case False{}:
      IO.die(Unit, 1, "ez: " ++ at ++ ": " ++ String.trim(text))
    case True{}:
      tell(says)

# the program started with its words on ez's own stdin, stdout and stderr,
# or the link written, and the status the program exited with, 0 when none
# was started. What the program prints reaches the person as it prints it,
# and it reads what ez would have read.
def exec.finish(fin: TP.Finish) -> IO(U32):
  match fin:
    case TP.Idle{}:
      IO.pure(U32, 0)
    case TP.Launch{bin, args}:
      Pass.run(List.append(&2, String, [bin], args))
    case TP.Link{bin, +dir, +name, says}:
      +at = dir ++ "/" ++ name
      do IO<U32>:
        IO.print_err(Say.linking(at))
        _mk : String <- R.exec(["mkdir", "-p", dir])
        +ln : String <- R.exec(["ln", "-sfn", bin, at])
        link.after(R.ok(ln), at, R.text(ln), says)
        return 0

# a plan, executed, and how it ends: with the status the planner gives its
# end and the program's status (`TP.code`, laws/ExitStatusSaysFailure.bend)
def exec.plan(+pl: TP.Plan) -> IO(Unit):
  TP.Plan{l, m, f, o} = pl
  do IO<Unit>:
    exec.lay(l)
    exec.make(m)
    s : U32 <- exec.finish(f)
    +code : U32 <- IO.pure(U32, TP.code(TP.exit(pl), s))
    Run.end.at(U32.is_eq(code, 0), code, LP.why(o))

# ---------------------------------------------------------------------------
# the loop

def loop.step(st: TP.Step, line: Net.Line, world: TW.World, go: TW.World -> IO(Unit)) -> IO(Unit):
  match st:
    case TP.Asking{asks, ups}:
      do IO<Unit>:
        rs : List<&2, TW.Reply> <- answer.all(asks)
        us : List<&2, Up.Reply> <- Run.answer.ups("", line, ups)
        go(TW.more(world, rs, us))
    case TP.Run{pl}:
      exec.plan(pl)

# the rounds the loop may take. The planner asks at most five rounds, so this
# is only a guard against a planner that keeps asking, and running out of it
# dies loudly.
def rounds() -> Nat:  # noqa: L001 the IO loop's fuel
  100n

# the loop, under fuel. Every round adds an answer, since the planner never
# asks what the World answers already, and it asks at most five rounds, so
# the fuel is only a guard.
def loop(fuel: Nat, +line: Net.Line, +world: TW.World) -> IO(Unit):  # noqa: L001 IO driver: the interpreter's loop
  match fuel:
    case 0n:
      IO.die(Unit, 1, "ez: ez tool kept asking questions")
    case 1n+f:
      loop.step(TP.step(world), line, world, w => loop(f, line, w))

# a variable, "" when it is unset
def var(name: String) -> IO(String):  # noqa: L001 IO: reads an environment variable
  do IO<String>:
    r : Result<&1, &1, U32 & String, String> <- IO.get_env(name)
    return Run.env.text(r)

# the bend on the PATH, as its banner's first line. A bend that does not
# answer is "", and its build fails on its own.
def bend.is() -> IO(String):
  do IO<String>:
    +out : String <- Bend.version()
    return Bool.pick(String, R.ok(out), line0(String.lines(String.trim(R.text(out)))), "")

# the variables the tool commands read
def env() -> IO(TW.Env):  # noqa: L001 IO: reads the environment
  do IO<TW.Env>:
    +b : String <- var("EZ_TOOL_BIN")
    +x : String <- var("XDG_BIN_HOME")
    +c : String <- var("XDG_CACHE_HOME")
    +h : String <- var("HOME")
    +p : String <- var("PATH")
    return TW.Env{b, x, c, h, p}

# the loop, on a World with nothing answered yet
def loop.on(+world: TW.World) -> IO(Unit):
  do IO<Unit>:
    line : Net.Line <- Net.fetch.line()
    loop(rounds(), line, world)

# the lock made for a hub package, kept in the cache; or, for a lock that
# could not be made, the reason said and the command over
def named.made(wrote: LP.Wrote, +outcome: LP.Outcome, +at: String) -> IO(String):
  match wrote:
    case LP.Put{+text}:
      do IO<String>:
        Run.write(at, text)
        return text
    case LP.Kept{}:
      IO.die(String, LP.status(outcome), LP.why(outcome))

# the lock of the project a hub package is built as, made as `ez lock` makes
# one, with nothing read from a library
def named.lock(world: TW.World, +hub: String, +nv: String, +at: String) -> IO(String):
  do IO<String>:
    line : Net.Line <- Net.fetch.line()
    +pl : LP.Plan <- Run.loop.from(WsUp.begin(WsUp.Alone{}, Named.locking(world, hub, nv)), "", line)
    named.made(LP.put.plan(pl, "ez.lock.toml"), Relock.outcome(pl), at)

# the tool built from the lock that was kept, or from one made now
def named.go(whole: Bool, +kept: TW.World, +world: TW.World, +hub: String, +nv: String, +at: String) -> IO(Unit):
  match whole:
    case True{}:
      loop.on(kept)
    case False{}:
      do IO<Unit>:
        lock : String <- named.lock(world, hub, nv, at)
        loop.on(Named.world.of(world, hub, nv, Some{lock}))

# a command, from where `Named.begin` says it begins
def begun(begin: Named.Begin, +world: TW.World) -> IO(Unit):  # noqa: L001 IO driver
  match begin:
    case Named.Given{}:
      loop.on(world)
    case Named.Homeless{hub, nv}:
      loop.on(Named.world.of(world, hub, nv, None{}))
    case Named.Refused{why}:
      IO.die(Unit, 1, why)
    case Named.Named{+hub, +nv, +at}:
      do IO<Unit>:
        got : Maybe<&2, String> <- F.read(at)
        +kept : TW.World <- IO.pure(TW.World, Named.world.of(world, hub, nv, got))
        named.go(Named.whole(kept), kept, world, hub, nv, at)

# one target, run, installed or upgraded, over the project's ledger and lock,
# building the file `want` names when it names one
def go(  # noqa: L001 IO driver
  act: TW.Act,
  +target: String,
  +want: String,
  +here: String,
  +vars: TW.Env,
  +bend: String,
  +led: Maybe<&2, String>,
  +lock: Maybe<&2, String>
) -> IO(Unit):
  +world = TW.start(act, target, want, here, vars, bend, led, lock)
  begun(Named.begin(world), world)

# the command, over the ledger and lock it reads, or why there is none
def read.then(
  got: WsTools.Read,
  act: TW.Act,
  +target: String,
  +want: String,
  +here: String,
  +vars: TW.Env,
  +bend: String
) -> IO(Unit):
  match got:
    case WsTools.Read{led, lock}:
      go(act, target, want, here, vars, bend, led, lock)
    case WsTools.Stop{why}:
      IO.die(Unit, 1, why)

# `ez tool run [--entry <file>] <target> [-- args…]`, `install` and `upgrade`
def run(act: TW.Act, +target: String, +want: String) -> IO(Unit):  # noqa: L001 IO entry of the command
  do IO<Unit>:
    +pwd : String <- R.exec(["pwd"])
    +vars : TW.Env <- env()
    +bend : String <- bend.is()
    files : WsTools.Files <- WsRun.tool.files()
    read.then(WsTools.read(Some{target}, files), act, target, want, String.trim(R.text(pwd)), vars, bend)

# every name a sync installs, in turn
def sync.all(
  ns: List<&2, String>,
  +here: String,
  +vars: TW.Env,
  +bend: String,
  +led: Maybe<&2, String>,
  +lock: Maybe<&2, String>
) -> IO(Unit):
  match ns:
    case []:
      IO.pure(Unit, Unit{})
    case +h <> t:
      do IO<Unit>:
        go(TW.Install{}, h, "", here, vars, bend, led, lock)
        sync.all(t, here, vars, bend, led, lock)

# a sync's names installed in turn, none when it refuses, and then its end
# (`TP.sync.outcome`)
def sync.go(
  +synced: TP.Sync,
  +here: String,
  +vars: TW.Env,
  +bend: String,
  +led: Maybe<&2, String>,
  +lock: Maybe<&2, String>
) -> IO(Unit):
  do IO<Unit>:
    sync.all(TP.sync.names(synced), here, vars, bend, led, lock)
    Run.end(TP.sync.outcome(synced))

# a sync over the ledger and lock it reads, or refused for why there is none
def sync.read(got: WsTools.Read, +here: String, +vars: TW.Env, +bend: String) -> IO(Unit):
  match got:
    case WsTools.Read{+led, +lock}:
      sync.go(TP.sync(led, lock), here, vars, bend, led, lock)
    case WsTools.Stop{why}:
      sync.go(TP.SyncNo{why}, here, vars, bend, None{}, None{})

# `ez tool sync`: every pin the ledger names, or, in a workspace, every
# ledger names, installed at its lock rev
def sync() -> IO(Unit):  # noqa: L001 IO entry of the command
  do IO<Unit>:
    +pwd : String <- R.exec(["pwd"])
    +vars : TW.Env <- env()
    +bend : String <- bend.is()
    files : WsTools.Files <- WsRun.tool.files()
    sync.read(WsTools.read(None{}, files), String.trim(R.text(pwd)), vars, bend)
