# ws/relock: `ez add` and `ez remove` in a workspace
# (laws/WorkspaceAddRemoveRelock.bend). Outside a workspace each runs its
# command's plan joined to a plain lock over the ledger it writes
# (add/relock.bend, remove/relock.bend, laws/AddRemoveRelock.bend). In a
# workspace the lock that ledger belongs to is the root's, so the command's
# own plan is joined instead to the plan a plain `ez lock` at the root makes
# (`U.plan`, ws/up.bend) over the workspace the command leaves: the root's
# ledger and every member's as git lists them, with the one the command
# writes in place of its own, joined (ws/joint.bend), the `.bend` files git
# lists under the root, and the lock's answers. The command runs where it
# is, so every path that lock writes is taken from the root's directory
# (`at.effect`), and no lock is written in a member.
#
# A ledger the add or remove writes at the root is written through the
# ledger model, which holds no `[workspace]` table, so it is written back with
# the table it had (`U.root.text`), as an upgrade writes the root's.
#
# An add of a package other ledgers of the workspace record at another
# version moves it in every one of them (ws/spread.bend,
# laws/WorkspaceAddMovesMembers.bend), and the import lines under the root
# with it (add/moves.bend, laws/AddMovesImports.bend), so the lock is planned
# over the ledgers and the files as those moves leave them.
import Base
import ../lock/plan.bend as LP
import ../lock/world.bend as LW
import ../lock/lock.bend as L
import ../lock/book.bend as Book
import ../ledger/manifest.bend as M
import ../ledger/render.bend as Rend
import ../ledger/upgrade.bend as Upg
import ../pkg/path.bend as P
import ../pkg/pkg.bend as K
import ../relock/relock.bend as R
import ../add/world.bend as A
import ../add/plan.bend as AP
import ../add/relock.bend as AR
import ../add/moves.bend as Mvs
import ../remove/plan.bend as RP
import ../remove/relock.bend as RR
import ./workspace.bend as W
import ./joint.bend as J
import ./shared.bend as Sh
import ./up.bend as U
import ./moved.bend as Mv
import ./spread.bend as Sp
import ./still.bend as Still

# what a command run in a workspace reads of its root: the root's directory,
# the path from it to where the command runs, the root's ledger, every other
# ez.toml git lists under it, the `.bend` files git lists under it, each path
# from the root, and the root's lock
type Rooted is Data:
  Rooted{
    at: String,
    rel: List<&2, String>,
    book: Book.Book,
    found: List<&2, J.Found>,
    listing: LW.Listing,
    lock: String
  }

# where a command runs: in a project of its own, or in a workspace
type Ws is Data:
  Own{}
  Inside{root: Rooted}

# the root's ledger and every other ez.toml git lists under the root
type Ledgers is Data:
  Ledgers{book: Book.Book, found: List<&2, J.Found>}

# the root's directory
def rooted.at(root: Rooted) -> String:
  Rooted{at, _rel, _book, _found, _listing, _lock} = root
  at

# the `.bend` files git lists under the root
def rooted.listing(root: Rooted) -> LW.Listing:
  Rooted{_at, _rel, _book, _found, listing, _lock} = root
  listing

# the root's lock
def rooted.lock(root: Rooted) -> String:
  Rooted{_at, _rel, _book, _found, _listing, lock} = root
  lock

# the root's ledger and every other ez.toml git lists, as the command found
# them
def rooted.ledgers(root: Rooted) -> Ledgers:
  Rooted{_at, _rel, book, found, _listing, _lock} = root
  Ledgers{book, found}

# ---------------------------------------------------------------------------
# the root's lock, run from where the command runs

# a place a tree is laid in, taken from the root: the root's committed
# `.ez/lib` for a committed tree, BEND_LIB as it is, and a directory under the
# root from the root
def at.place(+at: String, place: LP.Place) -> LP.Place:
  match place:
    case LP.Committed{}:
      LP.Under{at}
    case LP.Cache{}:
      LP.Cache{}
    case LP.Under{dir}:
      LP.Under{P.join(at, dir)}

# an effect of the root's lock as it is run from where the command runs:
# every path it writes taken from the root. Removing a committed tree is
# laying it with no file, which removes what was there and writes nothing.
def at.effect(+at: String, effect: LP.Effect) -> LP.Effect:
  match effect:
    case LP.Write{path, text}:
      LP.Write{P.join(at, path), text}
    case LP.Lay{place, hash, files}:
      LP.Lay{at.place(at, place), hash, files}
    case LP.Drop{hash}:
      LP.Lay{LP.Under{at}, hash, []}
    case LP.Say{text}:
      LP.Say{text}
    case LP.Name{nv, hash}:
      LP.Name{nv, hash}

# every effect of the root's lock, so
def at.effects(+at: String, es: List<&2, LP.Effect>) -> List<&2, LP.Effect>:
  match es:
    case []:
      []
    case hd <> tl:
      at.effect(at, hd) <> at.effects(at, tl)

# the root's lock plan, so
def at.plan(+at: String, pl: LP.Plan) -> LP.Plan:
  LP.Plan{es, outcome} = pl
  LP.Plan{at.effects(at, es), outcome}

# ---------------------------------------------------------------------------
# the root's ledger, keeping its `[workspace]` table

# a ledger the command writes at the root, once what it asks for is read: as
# the root's with the table it had, or as it is when it does not parse
def keep.parsed(rd: M.Read, +spec: W.Spec, root: W.Root, +text: String) -> String:
  match rd:
    case M.Good{mm}:
      U.root.text(mm, spec, root)
    case M.Bad{_why}:
      text

# once it is known whether the root's ledger, `old`, had a `[workspace]`
# table
def keep.read(rd: W.Read, +old: String, +text: String) -> String:
  match rd:
    case W.Root{+spec}:
      keep.parsed(M.parse(text), spec, W.root.of(old), text)
    case W.Lone{}:
      text
    case W.Bad{_why}:
      text

# the text a command writes as the root's ledger, which held `old`
def keep(+old: String, +text: String) -> String:
  keep.read(W.spec.of(old), old, text)

# a file the command writes, once it is known whether it is the ledger
def keep.write(hit: Bool, +old: String, +path: String, +text: String) -> LP.Effect:
  match hit:
    case True{}:
      LP.Write{path, keep(old, text)}
    case False{}:
      LP.Write{path, text}

# an effect of the command at the root, its ledger keeping its table
def keep.effect(+old: String, effect: LP.Effect) -> LP.Effect:
  match effect:
    case LP.Write{+path, text}:
      keep.write(String.eq(path, R.toml()), old, path, text)
    case LP.Lay{place, hash, files}:
      LP.Lay{place, hash, files}
    case LP.Drop{hash}:
      LP.Drop{hash}
    case LP.Say{text}:
      LP.Say{text}
    case LP.Name{nv, hash}:
      LP.Name{nv, hash}

# every effect of the command at the root, so
def keep.effects(+old: String, es: List<&2, LP.Effect>) -> List<&2, LP.Effect>:
  match es:
    case []:
      []
    case hd <> tl:
      keep.effect(old, hd) <> keep.effects(old, tl)

# the command's own plan, run at the path `rel` from the root, whose ledger
# is `old`: at the root, with the root's ledger keeping its table, and in a
# member as it is
def edit.at(rel: List<&2, String>, +old: String, pl: LP.Plan) -> LP.Plan:
  match rel:
    case []:
      LP.Plan{es, outcome} = pl
      LP.Plan{keep.effects(old, es), outcome}
    case _hd <> _tl:
      pl

# the command's own plan, in the workspace
def edit(root: Rooted, pl: LP.Plan) -> LP.Plan:
  Rooted{_at, rel, book, _found, _listing, _lock} = root
  edit.at(rel, Book.text(book), pl)

# ---------------------------------------------------------------------------
# the ledgers the command leaves

# a listed ez.toml, once it is known whether it is the one the command writes
def put.pick(
  hit: Bool,
  +path: String,
  was: Book.Book,
  +book: Book.Book,
  rest: List<&2, J.Found>
) -> List<&2, J.Found>:
  match hit:
    case True{}:
      J.Found{path, book} <> rest
    case False{}:
      J.Found{path, was} <> rest

# every listed ez.toml, the one at `path` holding `book`
def put.found(fs: List<&2, J.Found>, +path: String, +book: Book.Book) -> List<&2, J.Found>:
  match fs:
    case []:
      []
    case J.Found{+fp, ft} <> tl:
      rest = put.found(tl, path, book)
      put.pick(String.eq(fp, path), fp, ft, book, rest)

# the ledgers once the command at `rel` writes `new`: the root's, at the
# root, or the member's ez.toml under it
def ledgers.at(rel: List<&2, String>, +new: Book.Book, +book: Book.Book, +fs: List<&2, J.Found>) -> Ledgers:
  match rel:
    case []:
      Ledgers{Sh.left.pinned(new, book, W.shared.of(Book.text(book))), fs}
    case hd <> tl:
      Ledgers{book, put.found(fs, P.join(W.segs.text(hd <> tl), R.toml()), new)}

# the ledger the command leaves, an empty one when it leaves none, which only
# a command that refuses does
def new.of(led: Maybe<&2, Book.Book>) -> Book.Book:
  match led:
    case None{}:
      Book.alone("")
    case Some{book}:
      book

# the ledgers the command leaves, when its own plan, as the workspace runs it,
# is `pl`, the ledger that plan leaves is `next`, and it held `was` before
def ledgers(root: Rooted, pl: LP.Plan, next: M.Manifest, was: Maybe<&2, Book.Book>) -> Ledgers:
  Rooted{_at, rel, +book, fs, _listing, _lock} = root
  ledgers.at(rel, new.of(R.ledger(pl, next, was)), book, fs)

# ---------------------------------------------------------------------------
# the root's lock

# the lock at the root, as a plain `ez lock` there plans it: what its upgrade
# half needs and the World it reads, or why the ledgers cannot be joined
type Lock is Data:
  Lock{back: U.Back, world: LW.World}
  Stop{why: String}

# the World a plain `ez lock` reads at the root
def world(+at: String, led: Maybe<&2, Book.Book>, listing: LW.Listing, rs: List<&2, LW.Reply>) -> LW.World:
  LW.World{LW.Args{False{}, "", at}, led, listing, rs, []}

# the lock, once the ledgers were joined: as `ez lock` at the root reads it
# (ws/run.bend's `joint.at`), with the members' answers first
def lock.joint(
  jj: J.Joint,
  +at: String,
  +book: Book.Book,
  +spec: W.Spec,
  +fs: List<&2, J.Found>,
  +listing: LW.Listing,
  +lock: String,
  rs: List<&2, LW.Reply>
) -> Lock:
  match jj:
    case J.Lone{}:
      Lock{U.Alone{}, world(at, Some{book}, listing, rs)}
    case J.Clash{why}:
      Stop{why}
    case J.Joint{+mm}:
      Lock{U.Back{book, spec, fs, lock},
        world(at, Some{Book.alone(Rend.show(mm))}, listing,
          List.append(&2, LW.Reply, J.seeds(J.Joint{mm}, J.tree(fs, J.files(listing))), rs))}

# the lock, once the root's ledger is read
def lock.read(
  rd: W.Read,
  +at: String,
  +book: Book.Book,
  +fs: List<&2, J.Found>,
  +listing: LW.Listing,
  +lock: String,
  rs: List<&2, LW.Reply>
) -> Lock:
  match rd:
    case W.Lone{}:
      Lock{U.Alone{}, world(at, Some{book}, listing, rs)}
    case W.Bad{why}:
      Stop{why}
    case W.Root{+spec}:
      lock.joint(J.joint(book, fs, J.files(listing)), at, book, spec, fs, listing, lock, rs)

# the lock at the root over the ledgers the command leaves
def lock.of(lg: Ledgers, root: Rooted, rs: List<&2, LW.Reply>) -> Lock:
  Ledgers{+book, +fs} = lg
  Rooted{+at, _rel, _book, _found, +listing, +lock} = root
  lock.read(W.spec.of(Book.text(book)), at, book, fs, listing, lock, rs)

# whether two listings of committed files are one
def files.same(aa: List<&2, K.Source>, bb: List<&2, K.Source>) -> Bool:
  match aa bb:
    case Nil{} Nil{}:
      True{}
    case Nil{} Con{_b, _bt}:
      False{}
    case Con{_a, _at} Nil{}:
      False{}
    case Con{K.Source{aat, atext}, ar} Con{K.Source{bat, btext}, br}:
      here = Bool.and(String.eq(aat, bat), String.eq(atext, btext))
      rest = files.same(ar, br)
      Bool.and(here, rest)

# `lock.read` with the joint ledger of the listing already made
def lock.read.joined(
  rd: W.Read,
  jj: J.Joint,
  +at: String,
  +book: Book.Book,
  +fs: List<&2, J.Found>,
  +listing: LW.Listing,
  +lock: String,
  rs: List<&2, LW.Reply>
) -> Lock:
  match rd:
    case W.Lone{}:
      Lock{U.Alone{}, world(at, Some{book}, listing, rs)}
    case W.Bad{why}:
      Stop{why}
    case W.Root{+spec}:
      lock.joint(jj, at, book, spec, fs, listing, lock, rs)

# `lock.of`, taking a joint ledger made of the same files in place of making it
def lock.same(same: Bool, jj: J.Joint, lg: Ledgers, root: Rooted, rs: List<&2, LW.Reply>) -> Lock:
  match same:
    case False{}:
      lock.of(lg, root, rs)
    case True{}:
      Ledgers{+book, +fs} = lg
      Rooted{+at, _rel, _book, _found, +listing, +lock} = root
      lock.read.joined(W.spec.of(Book.text(book)), jj, at, book, fs, listing, lock, rs)

# `lock.of`, given what a cascade kept (laws/WorkspaceAddJoinedOnce.bend)
def lock.kept(kp: Mv.Joined, lg: Ledgers, +root: Rooted, rs: List<&2, LW.Reply>) -> Lock:
  match kp:
    case Mv.Unjoined{}:
      lock.of(lg, root, rs)
    case Mv.Joined{files, jj}:
      lock.same(files.same(files, J.files(rooted.listing(root))), jj, lg, root, rs)

# a refusal, with no effect
def stop(+why: String) -> LP.Plan:
  LP.Plan{[], LP.Refused{why}}

# the lock's plan
def lock.plan(lk: Lock) -> LP.Plan:
  match lk:
    case Lock{back, +world}:
      U.plan(back, world)
    case Stop{why}:
      stop(why)

# the lock's step
def lock.step(lk: Lock) -> LP.Step:
  match lk:
    case Lock{+back, +world}:
      U.step(back, world)
    case Stop{why}:
      LP.Run{stop(why)}

# the packages the lock records, none when it cannot be made
def lock.packs(lk: Lock) -> List<&2, L.Pack>:
  match lk:
    case Lock{_back, +world}:
      LP.packs(world)
    case Stop{_why}:
      []

# ---------------------------------------------------------------------------
# `ez add`

# the add's own plan, as the workspace runs it
def add.edit(+root: Rooted, +aw: A.World) -> LP.Plan:
  edit(root, AP.command(aw))

# the ledgers a dependency added leaves, once the root's ledger is read: each
# that records it with its entry moved
def spread.read(rd: W.Read, +book: Book.Book, +fs: List<&2, J.Found>, +ch: Sp.Change) -> Ledgers:
  match rd:
    case W.Root{+spec}:
      Ledgers{Sp.root.book(spec, book, ch), Sp.founds(fs, Sp.dirs(spec, book, fs), ch)}
    case W.Lone{}:
      Ledgers{book, fs}
    case W.Bad{_why}:
      Ledgers{book, fs}

# the ledgers a dependency added leaves
def spread(lg: Ledgers, +ch: Sp.Change) -> Ledgers:
  Ledgers{+book, +fs} = lg
  spread.read(W.spec.of(Book.text(book)), book, fs, ch)

# a dependency the add records, as the root reads it
def add.dep.of(root: Rooted, new: M.Dep) -> M.Dep:
  Rooted{_at, rel, _book, _found, _listing, _lock} = root
  J.dep.at(W.segs.text(rel), new)

# the dependency the add records, as the root reads it
def add.dep(root: Rooted, +aw: A.World) -> M.Dep:
  add.dep.of(root, AR.dep(aw))

# every dependency the ledgers of a workspace record, once the root's ledger
# is read
def entries.read(rd: W.Read, +book: Book.Book, +fs: List<&2, J.Found>) -> List<&2, M.Dep>:
  match rd:
    case W.Root{+spec}:
      List.append(&2, M.Dep, Sp.entries.read(Book.read(book), ""), Sp.entries.founds(fs, Sp.dirs(spec, book, fs)))
    case W.Lone{}:
      []
    case W.Bad{_why}:
      []

# every dependency the ledgers of a workspace record
def entries(lg: Ledgers) -> List<&2, M.Dep>:
  Ledgers{+book, +fs} = lg
  entries.read(W.spec.of(Book.text(book)), book, fs)

# what an add that records `dep`, as the root reads it, changes, by what the
# workspace records before it
def add.change.of(root: Rooted, +dep: M.Dep, +aw: A.World) -> Sp.Change:
  +ds = entries(rooted.ledgers(root))
  Sp.Change{Sp.gone(A.rename(aw), M.find(ds, M.dep.name(dep)), dep),
    Sp.Moving{Sp.olds(A.rename(aw), M.dep.name(dep), Sp.several(M.source.dep(dep), ds), ds), dep}}

# what the add changes
def add.change(+root: Rooted, +aw: A.World) -> Sp.Change:
  add.change.of(root, add.dep(root, aw), aw)

# the ledgers the add's own plan leaves
def add.own(+root: Rooted, +aw: A.World) -> Ledgers:
  ledgers(root, add.edit(root, aw), AR.left(aw), A.ledger(aw))

# the ledgers the add leaves
def add.ledgers(+root: Rooted, +aw: A.World) -> Ledgers:
  spread(add.own(root, aw), add.change(root, aw))

# what the import lines of a workspace have to stop naming, once the root's
# ledger is read: what each ledger's entry for the dependency moves from
def swaps.read(rd: W.Read, +book: Book.Book, +fs: List<&2, J.Found>, +ch: Sp.Change) -> List<&2, Upg.Swap>:
  match rd:
    case W.Root{+spec}:
      Mvs.join(Sp.swaps.read(Book.read(book), "", ch), Sp.swaps.founds(fs, Sp.dirs(spec, book, fs), ch))
    case W.Lone{}:
      []
    case W.Bad{_why}:
      []

# what the import lines of a workspace have to stop naming, for a dependency
# added to the ledgers a command found
def swaps.of(lg: Ledgers, +ch: Sp.Change) -> List<&2, Upg.Swap>:
  Ledgers{+book, +fs} = lg
  swaps.read(W.spec.of(Book.text(book)), book, fs, ch)

# the members imported by their hash that moves of import lines move in turn:
# one whose own import lines move has another hash (ws/moved.bend,
# laws/HashedMemberMovesCascade.bend), against the ledgers the add leaves
def swaps.turn(lg: Ledgers, +ss: List<&2, Upg.Swap>, +listing: LW.Listing, +lock: String) -> List<&2, Upg.Swap>:
  Ledgers{+book, +fs} = lg
  Mv.swaps(Mv.cascade(Mv.ctx(book, fs, J.files(Mvs.listing(ss, listing)), lock, "")))

# moves with those they make in turn, once it is known whether there are any
def swaps.on(ss: List<&2, Upg.Swap>, +lg: Ledgers, +listing: LW.Listing, +lock: String) -> List<&2, Upg.Swap>:
  match ss:
    case []:
      []
    case +hd <> +tl:
      List.append(&2, Upg.Swap, hd <> tl, swaps.turn(lg, hd <> tl, listing, lock))

# what the import lines under the root move from and to, by the entry the add
# replaces, `own`, what it moves, and the ledgers it leaves: that entry, those
# of every other ledger, and the members they move in turn
def add.swaps.of(+root: Rooted, own: List<&2, Upg.Swap>, +ch: Sp.Change, +lg: Ledgers) -> List<&2, Upg.Swap>:
  swaps.on(Mvs.join(own, swaps.of(rooted.ledgers(root), ch)), lg, rooted.listing(root), rooted.lock(root))

# the moves an add makes of import lines, and the joint ledger of the files
# they leave when the cascade's last is of those
type Turned is Data:
  Turned{swaps: List<&2, Upg.Swap>, joined: Mv.Joined}

def turned.swaps(tn: Turned) -> List<&2, Upg.Swap>:
  Turned{ss, _joined} = tn
  ss

def turned.joined(tn: Turned) -> Mv.Joined:
  Turned{_swaps, joined} = tn
  joined

# `swaps.on`, keeping that ledger (laws/WorkspaceAddJoinedOnce.bend)
def turned.on(ss: List<&2, Upg.Swap>, +lg: Ledgers, +listing: LW.Listing, +lock: String) -> Turned:
  match ss:
    case []:
      Turned{[], Mv.Unjoined{}}
    case +hd <> +tl:
      Ledgers{+book, +fs} = lg
      +cd = Mv.cascade.kept(book, fs, J.files(Mvs.listing(hd <> tl, listing)), lock)
      Turned{List.append(&2, Upg.Swap, hd <> tl, Mv.swaps(Mv.cascaded.moves(cd))), Mv.cascaded.joined(cd)}

# `add.swaps.of`, likewise
def add.turned(+root: Rooted, own: List<&2, Upg.Swap>, +ch: Sp.Change, +lg: Ledgers) -> Turned:
  turned.on(Mvs.join(own, swaps.of(rooted.ledgers(root), ch)), lg, rooted.listing(root), rooted.lock(root))

# what the import lines under the root move from and to
def add.swaps(+root: Rooted, +aw: A.World) -> List<&2, Upg.Swap>:
  add.swaps.of(root, AR.swaps(aw), add.change(root, aw), add.ledgers(root, aw))

# the root with its files as moves of their import lines leave them
def rooted.moved(root: Rooted, +ss: List<&2, Upg.Swap>) -> Rooted:
  Rooted{at, rel, book, found, listing, lock} = root
  Rooted{at, rel, book, found, Mvs.listing(ss, listing), lock}

# the root's lock over what the add leaves, with the answers the add has for
# it first
def add.lock(+root: Rooted, world: AR.World) -> Lock:
  AR.World{+aw, _listing, locks} = world
  lock.of(add.ledgers(root, aw), rooted.moved(root, add.swaps(root, aw)),
    List.append(&2, LW.Reply, AR.seeds(aw), locks))

# the ledgers a dependency moved in, written: from what they held when the
# add's own plan is done to what it leaves
def spread.writes(was: Ledgers, now: Ledgers, +name: String) -> List<&2, LP.Effect>:
  Ledgers{+ot, os} = was
  Ledgers{+nt, ns} = now
  Sp.write(name, R.toml(), Book.text(ot), Book.text(nt), Sp.writes(name, os, ns))

# what an add that records `new` writes under the root besides its own
# effects, by the ledgers its own plan leaves, those it leaves, and the moves
# it makes of import lines, run from where it runs: every other ledger it
# moves the dependency in, and every file whose import lines move
def add.moves.of(
  +root: Rooted,
  was: Ledgers,
  now: Ledgers,
  ss: List<&2, Upg.Swap>,
  +new: M.Dep
) -> List<&2, LP.Effect>:
  at.effects(rooted.at(root), List.append(&2, LP.Effect, spread.writes(was, now, M.dep.name(new)),
    Mvs.writes(ss, rooted.listing(root), new)))

# what the add writes under the root besides its own effects
def add.moves(+root: Rooted, +aw: A.World) -> List<&2, LP.Effect>:
  add.moves.of(root, add.own(root, aw), add.ledgers(root, aw), add.swaps(root, aw), AR.dep(aw))

# the note (laws/AddNotesUnlockedPackage.bend), over the root's lock
def add.notes(+lk: Lock, +aw: A.World) -> List<&2, LP.Effect>:
  AR.notes.of(AR.held(lock.packs(lk), AR.added(aw)), AR.added(aw))

# `ez add` in a workspace: the add, what it moves in the rest of the
# workspace, then the root's lock over what they leave, run from where the
# add runs
def add.plan(+root: Rooted, world: AR.World) -> LP.Plan:
  AR.World{+aw, +listing, +locks} = world
  +lk = add.lock(root, AR.World{aw, listing, locks})
  R.join(add.edit(root, aw), at.plan(rooted.at(root), lock.plan(lk)),
    List.append(&2, LP.Effect, add.moves(root, aw), add.notes(lk, aw)), AR.tail())

# the lock's step, once the add is planned and succeeds
def add.next.lock(st: LP.Step, +root: Rooted, +world: AR.World) -> AR.Next:
  AR.next.asks(R.asks(st), _u => add.plan(root, world))

# the add's plan made: refused, it is the plan; otherwise the lock is next
def add.next.made(refused: Bool, +root: Rooted, +world: AR.World) -> AR.Next:
  match refused:
    case True{}:
      AR.Planned{add.plan(root, world)}
    case False{}:
      add.next.lock(lock.step(add.lock(root, world)), root, world)

# the add's own step: its questions, or its plan made
def add.next.add(nx: AP.Next, +root: Rooted, +world: AR.World) -> AR.Next:
  match nx:
    case AP.AskGit{asks}:
      AR.AskGit{asks}
    case AP.AskHub{asks}:
      AR.AskHub{asks}
    case AP.Planned{pl}:
      add.next.made(R.refuses(pl), root, world)

# what the interpreter does next for `ez add`: in a project of its own, what
# add/relock.bend says; in a workspace, the add, then the root's lock
def add.next(ws: Ws, +world: AR.World) -> AR.Next:
  match ws:
    case Own{}:
      AR.next(world)
    case Inside{+root}:
      add.next.add(AP.next(AR.add(world)), root, world)

# `ez add`'s plan, wherever it runs
def add.planned(ws: Ws, world: AR.World) -> LP.Plan:
  match ws:
    case Own{}:
      AR.plan(world)
    case Inside{+root}:
      add.plan(root, world)

# ---------------------------------------------------------------------------
# `ez remove`

# the remove's own plan, as the workspace runs it
def remove.edit(+root: Rooted, +rw: RP.World) -> LP.Plan:
  edit(root, RP.plan(rw))

# the root's lock over what the remove leaves
def remove.lock(+root: Rooted, world: RR.World) -> Lock:
  RR.World{+rw, _here, _listing, locks} = world
  lock.of(ledgers(root, remove.edit(root, rw), RP.left(rw), RR.ledger.was(rw)), root, locks)

# the members as read over these ledgers
def remove.read(lg: Ledgers, +files: List<&2, K.Source>) -> J.Read:
  Ledgers{book, fs} = lg
  J.resolved(book, fs, files)

# the lines for the files of the package the remove runs in that still import
# what it removes (laws/WorkspaceRemoveStillImported.bend)
def remove.still(+root: Rooted, +rw: RP.World) -> List<&2, String>:
  Rooted{_at, +rel, +book, +fs, +listing, _lock} = root
  +files = J.files(listing)
  now = remove.read(ledgers(root, remove.edit(root, rw), RP.left(rw), RR.ledger.was(rw)), files)
  Still.of.listed(listing, J.resolved(book, fs, files), now, rel)

# whether the remove is refused before anything is asked for the lock
def remove.stops(ws: Ws, +rw: RP.World) -> Bool:
  match ws:
    case Own{}:
      R.refuses(RP.plan(rw))
    case Inside{+root}:
      still = remove.still(root, rw)
      Bool.or(R.refuses(RP.plan(rw)), Bool.not(List.is_empty(&2, String, still)))

# the remove, then the root's lock over what it leaves, run from where the
# remove runs
def remove.joined(+root: Rooted, world: RR.World) -> LP.Plan:
  RR.World{+rw, +here, +listing, +locks} = world
  +lk = remove.lock(root, RR.World{rw, here, listing, locks})
  R.join(remove.edit(root, rw), at.plan(rooted.at(root), lock.plan(lk)), [], RR.tail())

# that plan, unless a file still imports what is removed, which refuses with
# no effect
def remove.unless(still: List<&2, String>, pl: LP.Plan) -> LP.Plan:
  match still:
    case []:
      pl
    case hd <> tl:
      LP.Plan{[], LP.Refused{Still.why(hd <> tl) ++ RR.tail()}}

# `ez remove` in a workspace
def remove.plan(+root: Rooted, +world: RR.World) -> LP.Plan:
  remove.unless(remove.still(root, RR.remove(world)), remove.joined(root, world))

# the lock's step, once the remove succeeds
def remove.next.lock(st: LP.Step, +root: Rooted, +world: RR.World) -> RR.Next:
  RR.next.asks(R.asks(st), _u => remove.plan(root, world))

# the remove refused is the plan; otherwise the lock is next
def remove.next.made(refused: Bool, +root: Rooted, +world: RR.World) -> RR.Next:
  match refused:
    case True{}:
      RR.Planned{remove.plan(root, world)}
    case False{}:
      remove.next.lock(lock.step(remove.lock(root, world)), root, world)

# what the interpreter does next for `ez remove`: in a project of its own,
# what remove/relock.bend says; in a workspace, the remove, then the root's
# lock
def remove.next(ws: Ws, +world: RR.World) -> RR.Next:
  match ws:
    case Own{}:
      RR.next(world)
    case Inside{+root}:
      remove.next.made(remove.stops(Inside{root}, RR.remove(world)), root, world)

# `ez remove`'s plan, wherever it runs
def remove.planned(ws: Ws, world: RR.World) -> LP.Plan:
  match ws:
    case Own{}:
      RR.plan(world)
    case Inside{+root}:
      remove.plan(root, world)
