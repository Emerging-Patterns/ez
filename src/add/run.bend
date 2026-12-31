# add/run: the interpreter for `ez add`. It reads the directory it runs in,
# HOME, ez.toml, `.gitignore` and the `.bend` files git lists into a World,
# with a pin for everything ez.toml asks for (relock/run.bend), then loops: it
# asks the planner (ws/rounds.bend) what is still open, answers each question
# with the lock's interpreter (`Run.answer.ups`: what git prints for tags,
# HEAD or a ref, and a checkout at a rev with its NAR hash and every file's
# text; `Run.answer.all`: for a hub package's name, what the hub says the name
# names, and the package's manifest and files, and for the lock that follows
# the add, each package and name it reads, as `ez lock` answers them), and
# goes on from where they leave the add, until nothing is left to ask and the
# lock lacks no package a git dependency brings (lock/along.bend). Then it
# runs the planner's plan with the lock's effect runner (`Run.exec.plan`),
# which exits 1 with the reason when the plan refuses. A hub package given
# with no version has its version picked first (add/newest.bend), and a
# repository's package is settled before the add of it is planned
# (add/package.bend). It decides nothing; that it reads and executes
# faithfully is trusted in ez/app.bend.
# Trusted, not proved: in a workspace that shares a dependency the planner is
# run over the workspace with each shared section written out (`Fold.plain`,
# `Fold.seen`), and its plan is folded back before it is run (`Fold.folded`).
# ws/folded.bend decides both; that they are applied in that order, to these
# inputs, is read off this file.
# So is that `--workspace` is refused before anything else is read
# (`Fold.outside`), and that a shared name alone is planned as its entry
# (`Fold.words`).
import Base
import snap@1.7.0.0/main.bend as R
import ../io/file.bend as F
import ../lock/run.bend as Run
import ../lock/along.bend as Al
import ../lock/up.bend as Up
import ../lock/world.bend as W
import ../lock/book.bend as Book
import ../lock/lock.bend as L
import ../relock/run.bend as Pins
import ../hub/get.bend as Net
import ../lock/plan.bend as LP
import ./newest.bend as N
import ./package.bend as P
import ./world.bend as A
import ../ws/run.bend as WsRun
import ../ws/folded.bend as Fold
import ./relock.bend as AR
import ./rekeyed.bend as Rk
import ../ws/relock.bend as Rel
import ../ws/rounds.bend as Rd
import ../ws/opened.bend as O
import ../versions/said.bend as Said

# where the loop stands: the add, and what is known of the packages that may
# come along with a git dependency
type Stands is Data:  # noqa: L001 carried between the IO driver's steps
  Stands{at: Rd.At, known: Al.Known}

# the hash of the package an add that stands here records
def hash.at(at: Rd.At) -> String:
  match at:
    case Rd.Open{_world, _next}:
      ""
    case Rd.Locking{_edit, _moves, hash, _lk}:
      hash

# the add's end: its plan run, or the loop gone on with another World
def loop.end(
  mv: Al.Moved,
  +lib: String,
  +flag: Fold.Flag,
  +real: Rel.Ws,
  +ws: Rel.Ws,
  +at: Rd.At,
  pl: LP.Plan,
  go: Stands -> IO(Unit)
) -> IO(Unit):
  match mv:
    case Al.Stays{}:
      do IO<Unit>:
        was : Maybe<&2, String> <- F.read(Said.path(ws))
        own : Maybe<&2, String> <- F.read("ez.toml")
        Run.exec.plan(lib, Rk.rekeyed(real, F.text_of(own), Fold.folded(real, Fold.share(flag, hash.at(at), real),
          Said.added(ws, at, F.text_of(was), pl))))
    case Al.Moves{world, known}:
      go(Stands{Rd.at.onto(at, world), known})

# the planner's step: its questions answered and the loop gone round again,
# or its plan, which is run once the lock lacks nothing it can take along. The
# lock begins with the packages the one being rewritten took along.
def loop.step(
  st: AR.Next,
  +lib: String,
  +flag: Fold.Flag,
  +line: Net.Line,
  +real: Rel.Ws,
  +ws: Rel.Ws,
  now: Stands,
  go: Stands -> IO(Unit)
) -> IO(Unit):
  match st:
    case AR.AskGit{asks}:
      Stands{at, +known} = now
      do IO<Unit>:
        rs : List<&2, Up.Reply> <- Run.answer.ups(lib, line, asks)
        go(Stands{Rd.at.along(Rd.more.git(ws, at, rs), Al.known.pool(known)), known})
    case AR.AskHub{asks}:
      Stands{at, +known} = now
      do IO<Unit>:
        rs : List<&2, W.Reply> <- Run.answer.all(lib, line, asks)
        go(Stands{Rd.at.along(Rd.more.hub(ws, at, rs), Al.known.pool(known)), known})
    case AR.AskLock{asks}:
      Stands{at, known} = now
      do IO<Unit>:
        rs : List<&2, W.Reply> <- Run.answer.all(lib, line, asks)
        go(Stands{Rd.more.lock(at, rs), known})
    case AR.Planned{+pl}:
      Stands{+at, known} = now
      do IO<Unit>:
        mv : Al.Moved <- Run.along.read(Rd.at.reads(at), lib, line, pl, known)
        loop.end(mv, lib, flag, real, ws, at, pl, go)

# the rounds the loop may take. The add asks at most three rounds for a git
# target and two for a name; the lock after it asks a round per level of the
# import graph, as `ez lock` does (`Run.rounds`). This is only a guard against
# a planner that keeps asking, and running out of it dies loudly.
def rounds() -> Nat:  # noqa: L001 the IO loop's fuel
  100000n

# the planner's step where the loop stands
def stands.step(+ws: Rel.Ws, now: Stands) -> AR.Next:
  Stands{at, _known} = now
  Rd.round.now(ws, at)

# the loop, under fuel. Every round adds an answer, since the planner never
# asks what the World answers already, so the fuel is only a guard.
def loop(  # noqa: L001 IO driver: the interpreter's loop
  fuel: Nat,
  +lib: String,
  +flag: Fold.Flag,
  +line: Net.Line,
  +real: Rel.Ws,
  +ws: Rel.Ws,
  +now: Stands
) -> IO(Unit):
  match fuel:
    case 0n:
      IO.die(Unit, 1, "ez: ez add kept asking questions")
    case 1n+f:
      loop.step(stands.step(ws, now), lib, flag, line, real, ws, now, to => loop(f, lib, flag, line, real, ws, to))

# the package stage's step (add/package.bend): its questions answered and the
# stage gone round again, or the World the add goes on with
def packaged.step(
  st: P.Step,
  +lib: String,
  line: Net.Line,
  +aw: A.World,
  again: A.World -> IO(A.World)
) -> IO(A.World):
  match st:
    case P.Go{world}:
      IO.pure(A.World, world)
    case P.Ask{asks}:
      do IO<A.World>:
        rs : List<&2, Up.Reply> <- Run.answer.ups(lib, line, asks)
        again(A.more(aw, rs))
    case P.Stop{why}:
      IO.die(A.World, 1, why)

# the package stage, under the fuel the add's loop has
def packaged(  # noqa: L001 IO driver: the package stage's loop
  fuel: Nat,
  +lib: String,
  +line: Net.Line,
  +name: String,
  +aw: A.World
) -> IO(A.World):
  match fuel:
    case 0n:
      IO.die(A.World, 1, "ez: ez add kept asking questions")
    case 1n+f:
      packaged.step(P.step(name, aw), lib, line, aw, now => packaged(f, lib, line, name, now))

# the loop for an add of this target, with the ref a workspace gives it, of
# the package `--package` names, "" for none
def run.started(
  +lib: String,
  +flag: Fold.Flag,
  +line: Net.Line,
  +ws: Rel.Ws,
  +ls: W.Listing,
  +aw: A.World,
  +name: String,
  +to: String
) -> IO(Unit):
  do IO<Unit>:
    +out : Rel.Ws <- IO.pure(Rel.Ws, Fold.plain(ws))
    now : A.World <- packaged(rounds(), lib, line, name,
      Fold.seen.add(ws, A.aimed(aw, to, O.ref(ws, A.home(aw), to, A.ref(aw)))))
    was : Maybe<&2, String> <- F.read(Said.path(ws))
    +known : Al.Known <- IO.pure(Al.Known, Al.Known{Al.held.text(F.text_of(was)), []})
    loop(rounds(), lib, flag, line, ws, out,
      Stands{Rd.at.along(Rd.settle(out, AR.World{now, ls, []}), Al.known.pool(known)), known})

# whether anything by this name is where ez runs, asked only of a word that
# can name a hub package
def run.here(bare: Bool, +target: String) -> IO(Bool):
  match bare:
    case True{}:
      do IO<Bool>:
        +ck : String <- R.exec(["test", "-e", target])
        return R.ok(ck)
    case False{}:
      IO.pure(Bool, True{})

# the add, once its target is settled (add/newest.bend). Only the first step
# asks, so one that still does has nothing to go on with, and is refused.
def run.settled(st: N.Step, +lib: String, go: String -> IO(Unit)) -> IO(Unit):
  match st:
    case N.Go{target}:
      go(target)
    case N.Ask{_asks}:
      Run.exec.plan(lib, LP.Plan{[], LP.Refused{"ez: the hub was asked for a version twice"}})
    case N.Stop{why}:
      Run.exec.plan(lib, LP.Plan{[], LP.Refused{why}})

# the first step taken: the hub asked for a name's newest version when the
# planner asks for it
def run.first(st: N.Step, +lib: String, line: Net.Line, +aw: A.World, go: String -> IO(Unit)) -> IO(Unit):
  match st:
    case N.Ask{asks}:
      do IO<Unit>:
        rs : List<&2, W.Reply> <- Run.answer.all(lib, line, asks)
        run.settled(N.next(rs, aw), lib, go)
    case N.Go{target}:
      go(target)
    case N.Stop{why}:
      run.settled(N.Stop{why}, lib, go)

def run.inside.pick(fine: Bool, why: String) -> IO(Unit):
  match fine:
    case True{}:
      IO.pure(Unit, Unit{})
    case False{}:
      IO.die(Unit, 1, why)

# the add refused for where it runs, or nothing
def run.inside(+why: String) -> IO(Unit):
  run.inside.pick(String.is_empty(why), why)

# `ez add <target> [ref] [entry.bend] [--rename NAME] [--package NAME]
# [--workspace]`, of one package
def run.one(
  +target: String,
  +ref: String,
  +entry: String,
  +rename: String,
  +name: String,
  +share: Bool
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
    run.inside(Fold.outside(share, ws))
    +line : Net.Line <- Net.fetch.line()
    +pins : L.Pins <- Pins.pins(lib, line, String.trim(R.text(pwd)), ws, led, ls)
    +all : Rel.Ws <- IO.pure(Rel.Ws, O.ws(ws, pins))
    +near : Bool <- run.here(N.bare(target), target)
    +asked : Fold.Asked <- IO.pure(Fold.Asked, Fold.words(all, Fold.Asked{target, ref, entry, rename}, near))
    +aw : A.World <- IO.pure(A.World, A.World{Fold.args(asked), String.trim(R.text(pwd)), home, O.own(led, pins),
      F.text_of(ig), [], []})
    run.first(N.step.when(near, _m => O.member.named(all, Fold.target.of(asked)), _p => O.pins.deps(all), aw),
      lib, line, aw, to =>
      run.started(lib, Fold.Flag{share, Fold.rename.of(asked)}, line, all, ls, aw, name, to))

# the packages `--package` names, added one after another. A refusal ends ez,
# so the ones after it are not added, and the ones before it are.
def run.names(
  names: List<&2, String>,
  +target: String,
  +ref: String,
  +entry: String,
  +rename: String,
  +share: Bool
) -> IO(Unit):
  match names:
    case []:
      IO.pure(Unit, Unit{})
    case +hd <> tl:
      do IO<Unit>:
        run.one(target, ref, entry, rename, hd, share)
        run.names(tl, target, ref, entry, rename, share)

# the packages a line asks for, added, or the reason it asks for none
def run.wanted(
  wanted: P.Wanted,
  +target: String,
  +ref: String,
  +entry: String,
  +rename: String,
  +share: Bool
) -> IO(Unit):
  match wanted:
    case P.Each{names}:
      run.names(names, target, ref, entry, rename, share)
    case P.Refused{why}:
      IO.die(Unit, 1, why)

# `ez add`: each package `--package` names, or the one the line gives with none
def run(  # noqa: L001 IO entry of the command
  +target: String,
  +ref: String,
  +entry: String,
  +rename: String,
  +names: List<&2, String>,
  +share: Bool
) -> IO(Unit):
  run.wanted(P.wanted(names, rename), target, ref, entry, rename, share)
