# add/relock: `ez add` as it runs, the add and the lock in one plan
# (laws/AddRemoveRelock.bend). The add is planned as before (`AP.command`,
# add/plan.bend); once it is known to succeed, the plain `ez lock` planner
# is run over the World it leaves (`R.world`, relock/relock.bend): the
# ledger the add writes, the `.bend` files git lists, and the lock's
# answers. The package the add walked is handed to the lock as the answer
# for its hash, read as a tree under BEND_LIB, which is where the add lays
# it, so it is not read twice; a hub package's answers are the ones the add
# was given. Every other package the lock asks about is answered by the
# lock's interpreter as `ez lock` answers it.
#
# An add of a package the ledger records at another version moves it, and the
# import lines that name the old one move with it (add/moves.bend,
# laws/AddMovesImports.bend). The lock reads the files as those moves leave
# them.
#
# The plan, when both succeed: the add's effects, the files whose import
# lines move, a note when the lock does not hold the package added
# (laws/AddNotesUnlockedPackage.bend), then the lock's effects, the lock
# last. When either refuses, a refusal with no effect at all.
import Base
import ./world.bend as A
import ./plan.bend as AP
import ./hub.bend as H
import ./moves.bend as Mvs
import ../lock/plan.bend as P
import ../lock/world.bend as W
import ../lock/up.bend as Up
import ../lock/lock.bend as L
import ../ledger/manifest.bend as M
import ../ledger/render.bend as Rend
import ../ledger/upgrade.bend as U
import ../pkg/pkg.bend as K
import ../relock/relock.bend as R

# what `ez add` reads: the add's World, the `.bend` files git lists, and the
# answers to the lock's questions
type World is Data:
  World{add: A.World, listing: W.Listing, locks: List<&2, W.Reply>}

# the add's World
def add(world: World) -> A.World:
  World{a, _listing, _locks} = world
  a

# ---------------------------------------------------------------------------
# the lock's World

# this file's text when it is the one at the path, else the rest's. The rest
# arrives as a thunk, so the first hit ends the scan.
def found.pick(hit: Bool, body: String, rest: Unit -> String) -> String:
  match hit:
    case True{}:
      body
    case False{}:
      rest(Unit{})

# the text of the file at a path among a walk's files, "" when none is there
def text.at(fs: List<&2, K.Source>, +at: String) -> String:
  match fs:
    case []:
      ""
    case K.Source{+p, body} <> t:
      found.pick(String.eq(p, at), body, _u => text.at(t, at))

# the text of each file a manifest names, in its order
def texts(+fs: List<&2, K.Source>, items: List<&2, K.Item>) -> List<&2, String>:
  match items:
    case []:
      []
    case K.Item{at, _sum} <> t:
      text.at(fs, at) <> texts(fs, t)

# the package a walk made, as the answer to the lock's question about its
# hash: its manifest and the text of each file it names, read as a tree under
# BEND_LIB, which is where the add lays it. The lock checks it as it checks
# any tree there. A walk that made no package answers nothing.
def seed.of(walk: K.Walked) -> List<&2, W.Reply>:
  match walk:
    case K.Walked{h, _root, +fs, ss}:
      +manifest = K.manifest_of(ss)
      [W.Reply{W.Pkg{h, L.Hub{}, ""},
        W.Got{W.Lib{}, manifest, texts(fs, L.manifest.files(String.lines(manifest)))}}]
    case K.Asks{_at}:
      []
    case K.Refused{_why}:
      []

# the answers the add already has for the lock: a hub package's are those the
# hub gave the add, and a git package's is the package its walk made
def seeds.of(named: Bool, +aw: A.World) -> List<&2, W.Reply>:
  match named:
    case True{}:
      A.hubs(aw)
    case False{}:
      seed.of(AP.walked(aw))

# the answers the add already has for the lock, on the add's World
def seeds(+aw: A.World) -> List<&2, W.Reply>:
  seeds.of(A.named(aw), aw)

# the dependency the add records
def dep.of(named: Bool, +aw: A.World) -> M.Dep:
  match named:
    case True{}:
      H.added(aw)
    case False{}:
      AP.added(aw)

# the dependency the add records, on the add's World
def dep(+aw: A.World) -> M.Dep:
  dep.of(A.named(aw), aw)

# what the import lines have to stop naming once the add records `new`, and
# what they name instead: the entry it replaces, moved to it
def swaps.of(+new: M.Dep, +aw: A.World) -> List<&2, U.Swap>:
  Mvs.of(M.find(A.deps(aw), M.dep.name(new)), new)

# what the import lines have to stop naming on the add's World
def swaps(+aw: A.World) -> List<&2, U.Swap>:
  swaps.of(dep(aw), aw)

# the ledger an add that records `new` leaves
def left.of(new: M.Dep, +aw: A.World) -> M.Manifest:
  Rend.add.keep(A.manifest.of(A.read(aw)), new)

# the ledger the add leaves
def left(+aw: A.World) -> M.Manifest:
  left.of(dep(aw), aw)

# the World a plain `ez lock` reads once the add has run: the ledger it
# writes, the `.bend` files git lists with their import lines moved, and the
# answers it was given, the add's first
def lock.world(world: World) -> W.World:
  World{+a, listing, locks} = world
  R.world(A.here(a), R.ledger(AP.command(a), left(a), A.ledger(a)), Mvs.listing(swaps(a), listing),
    List.append(&2, W.Reply, seeds(a), locks))

# the plan of that lock
def lock(world: World) -> P.Plan:
  P.plan(lock.world(world))

# ---------------------------------------------------------------------------
# the note (laws/AddNotesUnlockedPackage.bend)

# the hash of the package the add records
def added.of(named: Bool, +aw: A.World) -> String:
  match named:
    case True{}:
      H.hash(aw)
    case False{}:
      AP.hash(aw)

# the hash of the package the add records, on the add's World
def added(+aw: A.World) -> String:
  added.of(A.named(aw), aw)

# whether the lock holds a package under the hash
def held(ps: List<&2, L.Pack>, +hash: String) -> Bool:
  match ps:
    case []:
      False{}
    case h <> t:
      L.any.step(String.eq(L.pack.hash(h), hash), _u => held(t, hash))

# the line that says the lock does not list the files of the package
def unlocked(+hash: String) -> String:
  "ez: no .bend file git lists imports " ++ hash ++ " yet, so ez.lock.toml does " ++
    "not list its files. Import it, `git add` the file, and run `ez lock`."

# the note: the line when the lock does not hold the package, none when it does
def notes.of(held: Bool, +hash: String) -> List<&2, P.Effect>:
  match held:
    case True{}:
      []
    case False{}:
      [P.Say{unlocked(hash)}]

# the note on a World
def notes(+world: World) -> List<&2, P.Effect>:
  notes.of(held(P.packs(lock.world(world)), added(add(world))), added(add(world)))

# ---------------------------------------------------------------------------
# the plan

# what is added after the lock's reason when the lock refuses: that nothing
# was written
def tail() -> String:
  "\nez: ez add wrote nothing, since it writes ez.toml and ez.lock.toml together"

# the files the add writes for the import lines it moves
def moves(world: World) -> List<&2, P.Effect>:
  World{+a, listing, _locks} = world
  Mvs.writes(swaps(a), listing, dep(a))

# `ez add` over a World: the add, the import lines it moves, then the lock
# over what they leave
def plan(world: World) -> P.Plan:
  World{+a, +listing, +locks} = world
  R.join(AP.command(a), lock(World{a, listing, locks}),
    List.append(&2, P.Effect, moves(World{a, listing, locks}), notes(World{a, listing, locks})), tail())

# whether `ez add` refuses on a World
def refuses(world: World) -> Bool:
  R.refuses(plan(world))

# ---------------------------------------------------------------------------
# the step

# what the interpreter does next: answer git's questions or the hub's for the
# add, answer the lock's, or run the plan
type Next is Data:
  AskGit{asks: List<&2, Up.Ask>}
  AskHub{asks: List<&2, W.Ask>}
  AskLock{asks: List<&2, W.Ask>}
  Planned{plan: P.Plan}

# a round of the lock's questions, or the plan when there are none, since a
# round with no question brings no answer and would be asked again
def next.asks(asks: List<&2, W.Ask>, pl: Unit -> P.Plan) -> Next:
  match asks:
    case []:
      Planned{pl(Unit{})}
    case hd <> tl:
      AskLock{hd <> tl}

# the lock's step, once the add is planned and succeeds
def next.lock(st: P.Step, +world: World) -> Next:
  next.asks(R.asks(st), _u => plan(world))

# the add's plan made: refused, it is the plan; otherwise the lock is next
def next.made(refused: Bool, +world: World) -> Next:
  match refused:
    case True{}:
      Planned{plan(world)}
    case False{}:
      next.lock(P.step(lock.world(world)), world)

def next.add(nx: AP.Next, +world: World) -> Next:
  match nx:
    case AP.AskGit{asks}:
      AskGit{asks}
    case AP.AskHub{asks}:
      AskHub{asks}
    case AP.Planned{pl}:
      next.made(R.refuses(pl), world)

# what the interpreter does next on a World
def next(+world: World) -> Next:
  next.add(AP.next(add(world)), world)

# the World with more of git's answers in the add's World
def more(world: World, rs: List<&2, Up.Reply>) -> World:
  World{a, listing, locks} = world
  World{A.more(a, rs), listing, locks}

# the World with more of the hub's answers in the add's World
def more.hub(world: World, rs: List<&2, W.Reply>) -> World:
  World{a, listing, locks} = world
  World{A.more.hub(a, rs), listing, locks}

# the World with more of the lock's answers in it
def more.lock(world: World, rs: List<&2, W.Reply>) -> World:
  World{a, listing, locks} = world
  World{a, listing, List.append(&2, W.Reply, locks, rs)}

# ---------------------------------------------------------------------------
# what the add decided, once

# what an add decided, which is all the lock after it, the import lines it
# moves and the note are planned from: its plan, the dependency it records,
# that package's hash, and the answers it has for the lock
type Did is Data:
  Did{command: P.Plan, dep: M.Dep, hash: String, seeds: List<&2, W.Reply>}

# what the add decided on its World, each part as the plan above reads it
def did(+aw: A.World) -> Did:
  Did{AP.command(aw), dep(aw), added(aw), seeds(aw)}

# what an add of a git package decided, by the package its walk made. The
# walk reads the whole package, and this reads it once.
def did.git(+walk: K.Walked, +aw: A.World) -> Did:
  Did{AP.made(walk, aw), AP.added.k(walk, aw), AP.hash.of(walk), seed.of(walk)}

# what an add of a hub package decided, by its hash, its files and their
# sources, as the hub answered them
def did.hub(+hash: String, +fs: List<&2, K.Item>, ss: List<&2, String>, +aw: A.World) -> Did:
  Did{H.made(hash, fs, ss, aw), H.dep.of(hash, fs, aw), hash, A.hubs(aw)}
