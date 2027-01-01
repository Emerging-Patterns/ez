# ws/up: `ez lock --upgrade` at a workspace root
# (laws/WorkspaceOnePinPerSource.bend). The upgrade is planned, as the lock
# is, on the joint ledger (ws/joint.bend), so a source a name declares moves
# once for the whole workspace. What it writes back is not the joint ledger,
# which no file holds: the one write of ez.toml the upgrade plans is
# replaced by a write of every ledger that declares a moved name, the root's
# and each member's, each dependency and tool taking its new pin from the
# joint ledger the upgrade leaves while keeping the source as that ledger
# records it, relative to its own directory, and every section written as
# what was asked for (lock/asks.bend). Every other effect of the plan
# is kept as it was. Ahead of the lock it writes every file a member's move
# changes (ws/moved.bend), with the dependencies' moves and the members' in it.
import Base
import ../ledger/manifest.bend as M
import ../ledger/render.bend as Rend
import ../toml/toml.bend as T
import ../lock/world.bend as LW
import ../lock/up.bend as LU
import ../ledger/upgrade.bend as U
import ../lock/plan.bend as LP
import ../lock/heard.bend as H
import ../lock/book.bend as Book
import ../lock/asks.bend as Asks
import ../lock/lock.bend as L
import ../pkg/pkg.bend as K
import ../relock/relock.bend as R
import ./workspace.bend as W
import ./joint.bend as J
import ./shared.bend as Sh
import ./moved.bend as Mv

# what the write-back needs: nothing, for a project of its own, or the
# root's ledger, what its `[workspace]` table says, every other ez.toml
# git lists under the root, and the text of the lock being rewritten, "" for
# none, which records each member's hash before it moved
# (laws/HashedMemberMovesCascade.bend)
type Back is Data:
  Alone{}
  Back{book: Book.Book, spec: W.Spec, found: List<&2, J.Found>, lock: String}

# ---------------------------------------------------------------------------
# a pin moved back into a ledger

# a source with the pin the joint ledger now gives it: a hub package's
# version, or the joint's commit, tag, root and narHash, with this ledger's
# own url and vendor bit
def source.back(own: M.Source, joint: M.Source) -> M.Source:
  match own:
    case M.Hub{nv}:
      match joint:
        case M.Hub{jn}:
          M.Hub{jn}
        case M.Git{_ju, _jr, _jt, _jo, _jn, _jv}:
          M.Hub{nv}
        case M.Member{_jp, _jm}:
          M.Hub{nv}
    case M.Git{url, _rev, _tag, _root, _nar, vend}:
      match joint:
        case M.Hub{_jn}:
          M.Git{url, _rev, _tag, _root, _nar, vend}
        case M.Git{_ju, jr, jt, jo, jn, _jv}:
          M.Git{url, jr, jt, jo, jn, vend}
        case M.Member{_jp, _jm}:
          M.Git{url, _rev, _tag, _root, _nar, vend}
    case M.Member{path, named}:
      M.Member{path, named}

# a dependency with the pin the joint ledger gives its name, by its own
# source: a workspace member's section is kept as it is written, since the
# hash and entry the joint ledger gives it are no ledger's to record
def dep.back.src(own: M.Source, +nn: String, +hh: String, +ee: String, joint: M.Dep) -> M.Dep:
  match own:
    case M.Member{path, nv}:
      M.Dep{nn, hh, ee, M.Member{path, nv}}
    case M.Hub{nv}:
      M.Dep{_jn, jh, je, js} = joint
      M.Dep{nn, jh, je, source.back(M.Hub{nv}, js)}
    case M.Git{url, rev, tag, root, nar, vend}:
      M.Dep{_jn, jh, je, js} = joint
      M.Dep{nn, jh, je, source.back(M.Git{url, rev, tag, root, nar, vend}, js)}

# a dependency with the pin the joint ledger gives its name
def dep.back.at(own: M.Dep, joint: M.Dep) -> M.Dep:
  M.Dep{nn, hh, ee, os} = own
  dep.back.src(os, nn, hh, ee, joint)

# a dependency of a ledger, after the upgrade
def dep.back(+own: M.Dep, +js: List<&2, M.Dep>) -> M.Dep:
  dep.back.at(own, M.find(js, M.dep.name(own)))

# every dependency of a ledger, after the upgrade
def deps.back(ds: List<&2, M.Dep>, +js: List<&2, M.Dep>) -> List<&2, M.Dep>:
  match ds:
    case []:
      []
    case +hd <> tl:
      dep.back(hd, js) <> deps.back(tl, js)

# a tool with the pin the joint ledger gives its name
def tool.back.at(own: M.Cli, joint: M.Cli) -> M.Cli:
  M.Cli{nn, ee, bb, os} = own
  M.Cli{_jn, _je, _jb, js} = joint
  M.Cli{nn, ee, bb, source.back(os, js)}

# a tool of a ledger, after the upgrade
def tool.back(+own: M.Cli, +ts: List<&2, M.Cli>) -> M.Cli:
  tool.back.at(own, M.tool.find(ts, M.tool.name(own)))

# every tool of a ledger, after the upgrade
def tools.back(ts: List<&2, M.Cli>, +js: List<&2, M.Cli>) -> List<&2, M.Cli>:
  match ts:
    case []:
      []
    case +hd <> tl:
      tool.back(hd, js) <> tools.back(tl, js)

# a ledger after the upgrade, every pin taken from the joint ledger
def ledger.back(mm: M.Manifest, joint: M.Manifest) -> M.Manifest:
  M.Manifest{nn, ee, bb, hh, pa, pv, ds, ts} = mm
  M.Manifest{_jn, _je, _jb, _jh, _jpa, _jpv, +jd, +jt} = joint
  M.Manifest{nn, ee, bb, hh, pa, pv, deps.back(ds, jd), tools.back(ts, jt)}

# ---------------------------------------------------------------------------
# the root's ledger, written back with its `[workspace]` table

# texts written as a TOML array of strings
def array.items(ts: List<&2, String>) -> String:
  match ts:
    case []:
      ""
    case +hd <> []:
      T.quote(hd)
    case +hd <> tl:
      T.quote(hd) ++ ", " ++ array.items(tl)

# every entry as it was written
def entries.text(es: List<&2, W.Entry>) -> List<&2, String>:
  match es:
    case []:
      []
    case hd <> tl:
      W.entry.text(hd) <> entries.text(tl)

# every path as it was written
def paths.text(ps: List<&2, List<&2, String>>) -> List<&2, String>:
  match ps:
    case []:
      []
    case hd <> tl:
      W.segs.text(hd) <> paths.text(tl)

# the `[workspace]` table, as it says what it says
def spec.text(spec: W.Spec) -> String:
  W.Spec{es, ex, sh} = spec
  "[workspace]\nmembers = [" ++ array.items(entries.text(es)) ++ "]\nexclude = [" ++
    array.items(paths.text(ex)) ++ "]\n" ++ Sh.text(sh)

# the root's ledger as a file: its package table when it has one, which a
# virtual root does not, its dependencies and tools, and its `[workspace]`
def root.text(+mm: M.Manifest, +spec: W.Spec, +root: W.Root) -> String:
  +body = Rend.text(mm)
  T.normal(Bool.pick(String, W.root.member(root), body, String.drop(body, 10n)) ++ spec.text(spec))

# ---------------------------------------------------------------------------
# the writes

# a ledger written back when the upgrade changed what it holds, and left as
# it was otherwise
def write.if(+mm: M.Manifest, +joint: M.Manifest, +at: String, +text: String) -> List<&2, LP.Effect>:
  Bool.pick(List<&2, LP.Effect>, String.eq(Rend.show(mm), Rend.show(ledger.back(mm, joint))),
    [], [LP.Write{at, text}])

# a member's ledger, written back at its directory's ez.toml
def member.write(
  rd: M.Read,
  +was: List<&2, M.Dep>,
  +ds: List<&2, String>,
  +joint: M.Manifest
) -> List<&2, LP.Effect>:
  match rd:
    case M.Bad{_why}:
      []
    case M.Good{+mm}:
      write.if(mm, joint, W.segs.text(ds) ++ "/ez.toml", Asks.show(was, ledger.back(mm, joint)))

# a member's ledger written back, or, for another's, nothing
def found.pick(hit: Bool, +book: Book.Book, +ds: List<&2, String>, +joint: M.Manifest) -> List<&2, LP.Effect>:
  match hit:
    case True{}:
      member.write(Book.read(book), Asks.written(Some{book}), ds, joint)
    case False{}:
      []

# one ez.toml git listed, written back when it is a member's
def found.write(
  lg: Maybe<&2, W.Ledger>,
  +book: Book.Book,
  +dirs: List<&2, List<&2, String>>,
  +joint: M.Manifest
) -> List<&2, LP.Effect>:
  match lg:
    case None{}:
      []
    case Some{ll}:
      +ds = W.ledger.dir(ll)
      found.pick(W.has(dirs, ds), book, ds, joint)

# every member's ledger the upgrade changed, written back
def members.write(
  fs: List<&2, J.Found>,
  +dirs: List<&2, List<&2, String>>,
  +joint: M.Manifest
) -> List<&2, LP.Effect>:
  match fs:
    case []:
      []
    case J.Found{+pp, +book} <> tl:
      List.append(&2, LP.Effect, found.write(W.ledger.of(pp, Book.text(book)), book, dirs, joint),
        members.write(tl, dirs, joint))

# ---------------------------------------------------------------------------
# the shared entries after the upgrade (laws/WorkspaceSharedMoves.bend)

# a shared entry, with its pin, after the upgrade: the pin the joint ledger
# gives its name, or, for one no ledger takes, the pin it had
def shared.back(+filled: M.Dep, +js: List<&2, M.Dep>) -> M.Dep:
  Bool.pick(M.Dep, Sh.has(js, M.dep.name(filled)), dep.back(filled, js), filled)

# an entry as ez.toml is to hold it, `filled` it with its pin before
def shared.ask(+entry: M.Dep, +filled: M.Dep, +after: M.Dep) -> M.Dep:
  Sh.ask.after(String.eq(Rend.dep(after), Rend.dep(filled)), [entry], entry, after)

# one entry after the upgrade, `recs` the pins of the lock before it
def shared.moved.one(+entry: M.Dep, +recs: List<&2, M.Dep>, +js: List<&2, M.Dep>) -> M.Dep:
  +filled = Sh.fill.one(entry, recs)
  shared.ask(entry, filled, shared.back(filled, js))

# every entry, so
def shared.moved.all(ds: List<&2, M.Dep>, +recs: List<&2, M.Dep>, +js: List<&2, M.Dep>) -> List<&2, M.Dep>:
  match ds:
    case []:
      []
    case hd <> tl:
      shared.moved.one(hd, recs, js) <> shared.moved.all(tl, recs, js)

# what `[workspace]` says after the upgrade, `pins` those of the lock before
# it and `joint` the joint ledger it leaves
def spec.moved(spec: W.Spec, pins: L.Pins, joint: M.Manifest) -> W.Spec:
  W.Spec{es, ex, sh} = spec
  L.Pins{recs, _tools} = pins
  M.Manifest{_n, _e, _b, _h, _pa, _pv, js, _ts} = joint
  W.Spec{es, ex, shared.moved.all(sh, recs, js)}

# whether the upgrade changes the root's ledger: a section of it, or a shared
# entry
def root.moves(+mm: M.Manifest, +joint: M.Manifest, +spec: W.Spec, +next: W.Spec) -> Bool:
  Bool.not(Bool.and(String.eq(Rend.show(mm), Rend.show(ledger.back(mm, joint))),
    String.eq(spec.text(spec), spec.text(next))))

# the root's ledger written, once it is known whether the upgrade changes it
def root.put(moves: Bool, +text: String) -> List<&2, LP.Effect>:
  match moves:
    case True{}:
      [LP.Write{"ez.toml", text}]
    case False{}:
      []

# the root's ledger, written back when the upgrade changed it
def root.write(
  rd: M.Read,
  +was: List<&2, M.Dep>,
  +spec: W.Spec,
  +root: W.Root,
  +joint: M.Manifest,
  +pins: L.Pins
) -> List<&2, LP.Effect>:
  match rd:
    case M.Bad{_why}:
      []
    case M.Good{+mm}:
      +next = spec.moved(spec, pins, joint)
      root.put(root.moves(mm, joint, spec, next),
        root.text(Asks.ledger(was, ledger.back(mm, joint)), next, root))

# every ledger the upgrade changed, the root's first, once the member set is
# known
def writes.members(
  ms: W.Members,
  +book: Book.Book,
  +spec: W.Spec,
  +fs: List<&2, J.Found>,
  +joint: M.Manifest
) -> List<&2, LP.Effect>:
  match ms:
    case W.Refused{_why}:
      []
    case W.Members{_root, +dirs}:
      List.append(&2, LP.Effect, root.write(Book.read(book), Asks.written(Some{book}), spec,
        W.root.of(Book.text(book)), joint, Book.held(book)),
        members.write(fs, dirs, joint))

# every ledger the upgrade changed, once the joint ledger it leaves was read
def writes.joint(joint: M.Read, +book: Book.Book, +spec: W.Spec, +fs: List<&2, J.Found>) -> List<&2, LP.Effect>:
  match joint:
    case M.Bad{_why}:
      []
    case M.Good{+jm}:
      writes.members(W.members(spec, W.root.of(Book.text(book)), J.ledgers(fs)), book, spec, fs, jm)

# every ledger the upgrade changed, from the joint ledger it leaves
def writes(back: Back, joint: M.Read) -> List<&2, LP.Effect>:
  match back:
    case Alone{}:
      []
    case Back{+book, +spec, +fs, _lock}:
      writes.joint(joint, book, spec, fs)

# a write kept, or, when it is of ez.toml, the ledgers' in its place
def effect.write(
  hit: Bool,
  at: String,
  text: String,
  ws: List<&2, LP.Effect>,
  rest: List<&2, LP.Effect>
) -> List<&2, LP.Effect>:
  match hit:
    case True{}:
      List.append(&2, LP.Effect, ws, rest)
    case False{}:
      LP.Write{at, text} <> rest

# one effect of the plan: the write of ez.toml replaced by the ledgers'
def effect.back(effect: LP.Effect, +ws: List<&2, LP.Effect>, rest: List<&2, LP.Effect>) -> List<&2, LP.Effect>:
  match effect:
    case LP.Write{+at, text}:
      effect.write(String.eq(at, "ez.toml"), at, text, ws, rest)
    case LP.Lay{pl, hash, files}:
      LP.Lay{pl, hash, files} <> rest
    case LP.Drop{hash}:
      LP.Drop{hash} <> rest
    case LP.Say{text}:
      LP.Say{text} <> rest
    case LP.Name{nv, hash}:
      LP.Name{nv, hash} <> rest

# every effect, with the write of ez.toml replaced
def effects.back(es: List<&2, LP.Effect>, +ws: List<&2, LP.Effect>) -> List<&2, LP.Effect>:
  match es:
    case []:
      []
    case hd <> tl:
      rest = effects.back(tl, ws)
      effect.back(hd, ws, rest)

# the plan with its write of ez.toml replaced by the ledgers'
def plan.back(pl: LP.Plan, +ws: List<&2, LP.Effect>) -> LP.Plan:
  LP.Plan{es, outcome} = pl
  LP.Plan{effects.back(es, ws), outcome}

# ---------------------------------------------------------------------------
# members imported by their hash (laws/HashedMemberMovesCascade.bend)

# the World an upgrade plans on, and the files it rewrites
type Up is Data:
  Up{world: LW.World, edits: List<&2, LP.Effect>}

# the committed files a World lists
def files.of(world: LW.World) -> List<&2, K.Source>:
  LW.World{_args, _ledger, listing, _replies, _ups} = world
  J.files(listing)

# the import lines an upgrade moves for the dependencies it moves, as decided
# on a World: none while it still asks, or once it refuses
def moves.up(world: LW.World) -> List<&2, U.Swap>:
  LW.World{args, +ledger, _listing, _replies, ups} = world
  LU.next.swaps(LW.next(args, ledger, ups))

# an upgrade at a workspace root, once its moves are known, `es` its
# dependencies' and `ms` its members': the World it plans on, and the writes
# of the files a member's move changes
def up.moves(
  +ms: List<&2, Mv.Shift>,
  +es: List<&2, U.Swap>,
  +book: Book.Book,
  +fs: List<&2, J.Found>,
  +world: LW.World
) -> Up:
  +files = files.of(world)
  +done = Mv.after(es, files)
  +walked = Mv.rewrite(Mv.swaps(ms), done)
  Up{Mv.world.moved(J.joint(book, fs, walked), fs, Mv.rewrite(Mv.swaps(ms), files), walked, world),
    Mv.edits(Mv.swaps(ms), done)}

# the members an upgrade moves whose dependencies' moves are `es`
def cascaded(
  es: List<&2, U.Swap>,
  +book: Book.Book,
  +fs: List<&2, J.Found>,
  +lock: String,
  +world: LW.World
) -> List<&2, Mv.Shift>:
  Mv.cascade.after(Mv.ctx.up(book, fs, files.of(world), es, lock, LW.args.only(world), LW.ledger.of(world)))

# ---------------------------------------------------------------------------
# what an upgrade at a workspace root works out once
# (laws/WorkspaceUpgradeKeptOnce.bend). The joint ledger an upgrade leaves,
# the files it rewrites and its members' packages come of the ledgers, the
# lock being rewritten, the committed files, `--package` and the import lines
# its dependencies' moves rewrite. The interpreter makes them before the first
# round with no line rewritten, and once more when the upgrade has decided,
# if it rewrites any. Every round after that and the plan are put to them.

# nothing kept, for what is no upgrade at a workspace root, or: the joint
# ledger over the rewritten files, the files as the planner is given them, the
# answers for the members, and the writes of the files that changed
type Kept is Data:
  Unkept{}
  Kept{jj: J.Joint, files: List<&2, LW.Source>, seeds: List<&2, LW.Reply>, edits: List<&2, LP.Effect>}

# what an upgrade keeps, from its members' moves `ms` and the joint ledger
# over the files as they and its dependencies' moves leave them
def keep.on(
  +ms: List<&2, Mv.Shift>,
  +es: List<&2, U.Swap>,
  +jj: J.Joint,
  +fs: List<&2, J.Found>,
  +world: LW.World
) -> Kept:
  +files = files.of(world)
  +done = Mv.after(es, files)
  Kept{jj, Mv.sources(Mv.rewrite(Mv.swaps(ms), files)), J.seeds(jj, J.tree(fs, Mv.rewrite(Mv.swaps(ms), done))),
    Mv.edits(Mv.swaps(ms), done)}

# what an upgrade keeps, once its members' moves are known
def keep.moves(
  +ms: List<&2, Mv.Shift>,
  +es: List<&2, U.Swap>,
  +book: Book.Book,
  +fs: List<&2, J.Found>,
  +world: LW.World
) -> Kept:
  keep.on(ms, es, J.joint(book, fs, Mv.rewrite(Mv.swaps(ms), Mv.after(es, files.of(world)))), fs, world)

# what an upgrade keeps once a round is known to move no member further or
# not: with none further, the joint ledger that round made is the one the
# moves leave, so it is not made again, and otherwise the rounds go on,
# `goon`
def keep.round(
  same: Bool,
  +ms: List<&2, Mv.Shift>,
  goon: Unit -> List<&2, Mv.Shift>,
  jj: J.Joint,
  +es: List<&2, U.Swap>,
  +book: Book.Book,
  +fs: List<&2, J.Found>,
  +world: LW.World
) -> Kept:
  match same:
    case True{}:
      keep.on(ms, es, jj, fs, world)
    case False{}:
      keep.moves(goon(Unit{}), es, book, fs, world)

# what an upgrade keeps from the first moves, when there are any: a round of
# the cascade made here, whose joint ledger is kept when it is the last
def keep.turn(
  cx: Mv.Ctx,
  +ms: List<&2, Mv.Shift>,
  +es: List<&2, U.Swap>,
  +book: Book.Book,
  +fs: List<&2, J.Found>,
  +world: LW.World
) -> Kept:
  Mv.Ctx{+bk, +fd, +fl, +old, +base, +only} = cx
  +jj = J.joint(bk, fd, Mv.rewrite(Mv.swaps(ms), fl))
  +next = Mv.moves(old, Mv.now(jj), base, only)
  keep.round(Mv.moves.eq(ms, next), ms,
    _u => Mv.cascade.go(List.length(&2, Mv.Held, old), Mv.Ctx{bk, fd, fl, old, base, only}, next), jj, es, book, fs,
    world)

# what an upgrade keeps once it is known which members move before any
# member's line is rewritten: with none, no round of the cascade moves one
# either, no file changes by one, and the joint ledger the moves are weighed
# against is the one the upgrade leaves, so it is made once
def keep.first(
  +first: List<&2, Mv.Shift>,
  cx: Mv.Ctx,
  jj: J.Joint,
  +es: List<&2, U.Swap>,
  +book: Book.Book,
  +fs: List<&2, J.Found>,
  +world: LW.World
) -> Kept:
  match first:
    case []:
      +jj0 = jj
      +files = files.of(world)
      Kept{jj0, Mv.sources(files), J.seeds(jj0, J.tree(fs, Mv.after(es, files))), []}
    case _h <> _t:
      keep.turn(cx, first, es, book, fs, world)

# what an upgrade keeps whose dependencies' moves are `es`
# (laws/WorkspaceUpgradeKeptOnce.bend)
def keep(+es: List<&2, U.Swap>, +book: Book.Book, +fs: List<&2, J.Found>, +lock: String, +world: LW.World) -> Kept:
  +base = Mv.now.ledger(LW.ledger.of(world))
  +old = Mv.old.of(lock, LW.ledger.of(world), files.of(world))
  +only = LW.args.only(world)
  +done = Mv.after(es, files.of(world))
  +left = J.joint(book, fs, done)
  keep.first(Mv.moves(old, Mv.now(left), base, only), Mv.Ctx{book, fs, done, old, base, only}, left, es, book, fs,
    world)

def kept.at(
  up: Bool,
  +es: List<&2, U.Swap>,
  +book: Book.Book,
  +fs: List<&2, J.Found>,
  +lock: String,
  +world: LW.World
) -> Kept:
  match up:
    case True{}:
      keep(es, book, fs, lock, world)
    case False{}:
      Unkept{}

# what is kept when the upgrade's dependencies' moves are `es`
def kept.with(+es: List<&2, U.Swap>, back: Back, +world: LW.World) -> Kept:
  match back:
    case Alone{}:
      Unkept{}
    case Back{+book, _spec, +fs, +lock}:
      kept.at(LW.args.upgrade(world), es, book, fs, lock, world)

# what it keeps before the upgrade has moved anything
def kept.begin(back: Back, +world: LW.World) -> Kept:
  kept.with([], back, world)

# ---------------------------------------------------------------------------
# which of the dependencies' moves reach a member

# whether dependencies' moves change what was kept before any dependency moved:
# they rewrite a line of some member's package, so that member has another
# hash, or a member moves already, so that the files its move writes have to
# hold theirs
def reaches(+es: List<&2, U.Swap>, kp: Kept) -> Bool:
  match kp:
    case Unkept{}:
      False{}
    case Kept{_jj, _files, seeds, edits}:
      Bool.or(Bool.not(List.is_empty(&2, LP.Effect, edits)), Mv.rewrites(es, Mv.texts(seeds)))

def felt.at(hit: Bool, es: List<&2, U.Swap>) -> List<&2, U.Swap>:
  match hit:
    case True{}:
      es
    case False{}:
      []

# the dependencies' moves the members are worked out again for: all of them
# when they reach a member, and none otherwise, since `kp`, kept before any,
# is then what would be kept.
# Trusted, not proved: a member's walk reads no file of the project but its
# package's, so moves that rewrite no line of any member's package leave every
# member's hash as it was.
def felt(+es: List<&2, U.Swap>, kp: Kept) -> List<&2, U.Swap>:
  felt.at(reaches(es, kp), es)

# what `ez lock` would keep of a World
def kept(+back: Back, +world: LW.World) -> Kept:
  kept.with(felt(moves.up(world), kept.begin(back, world)), back, world)

# what was kept before any dependency moved, made again when one has and it
# reaches a member
def renewed.at(es: List<&2, U.Swap>, kp: Kept, back: Back, +world: LW.World) -> Kept:
  match es:
    case []:
      kp
    case hd <> tl:
      kept.with(hd <> tl, back, world)

# what `ez lock` keeps after answers that may have decided the upgrade
def renewed(+kp: Kept, +back: Back, +world: LW.World) -> Kept:
  renewed.at(felt(moves.up(world), kp), kp, back, world)

# ---------------------------------------------------------------------------
# the upgrade, as it is decided on one World

# the upgrade whose dependencies' moves are `es`
def up.with(+es: List<&2, U.Swap>, +book: Book.Book, +fs: List<&2, J.Found>, +lock: String, +world: LW.World) -> Up:
  up.moves(cascaded(es, book, fs, lock, world), es, book, fs, world)

# an upgrade at a workspace root: every member it moves (ws/moved.bend), its
# import lines rewritten, until none moves further, over the files as the
# dependencies it moves leave them
def up.of(+book: Book.Book, +fs: List<&2, J.Found>, +lock: String, +world: LW.World) -> Up:
  up.with(felt(moves.up(world), keep([], book, fs, lock, world)), book, fs, lock, world)

# the World an upgrade plans on
def up.world(got: Up) -> LW.World:
  Up{w2, _eds} = got
  w2

# the World `ez lock` plans on at a workspace root: a plain lock's as it is,
# and an upgrade's with every moved member's import lines rewritten
def world.at(up: Bool, +book: Book.Book, +fs: List<&2, J.Found>, +lock: String, +world: LW.World) -> LW.World:
  match up:
    case True{}:
      up.world(up.of(book, fs, lock, world))
    case False{}:
      world

# the World `ez lock` plans on
def plans.on(back: Back, +world: LW.World) -> LW.World:
  match back:
    case Alone{}:
      world
    case Back{+book, _spec, +fs, +lock}:
      world.at(LW.args.upgrade(world), book, fs, lock, world)

# why a plain lock at a workspace root refuses before it asks anything: a
# committed line names the hash the lock being rewritten records for a member
# that has moved since. "" when it does not, and always for an upgrade, which
# rewrites the line, and for a project of its own.
def stale.at(up: Bool, +lock: String, +world: LW.World) -> String:
  match up:
    case True{}:
      ""
    case False{}:
      Mv.stale.world(lock, world)

# and at the root as the command found it
def stale(back: Back, +world: LW.World) -> String:
  match back:
    case Alone{}:
      ""
    case Back{_book, _spec, _fs, +lock}:
      stale.at(LW.args.upgrade(world), lock, world)

# the plan that refuses, writing nothing
def refused(+why: String) -> LP.Plan:
  LP.Plan{[], LP.Refused{why}}

# a plan's effect with the rest behind it, or, for the lock's write, with
# these writes ahead of it
def lock.at(
  hit: Bool,
  eds: List<&2, LP.Effect>,
  hd: LP.Effect,
  tl: List<&2, LP.Effect>,
  rest: List<&2, LP.Effect>
) -> List<&2, LP.Effect>:
  match hit:
    case True{}:
      List.append(&2, LP.Effect, eds, hd <> tl)
    case False{}:
      hd <> rest

# one effect of a plan, with what is behind it
def before.one(
  effect: LP.Effect,
  eds: List<&2, LP.Effect>,
  tl: List<&2, LP.Effect>,
  rest: List<&2, LP.Effect>
) -> List<&2, LP.Effect>:
  match effect:
    case LP.Write{+at, text}:
      lock.at(String.eq(at, LP.lockfile()), eds, LP.Write{at, text}, tl, rest)
    case LP.Lay{pl, hash, files}:
      LP.Lay{pl, hash, files} <> rest
    case LP.Drop{hash}:
      LP.Drop{hash} <> rest
    case LP.Say{text}:
      LP.Say{text} <> rest
    case LP.Name{nv, hash}:
      LP.Name{nv, hash} <> rest

# a plan's effects with these writes ahead of the lock's, which stays last, or
# after them all when it writes no lock
def edits.before(+eds: List<&2, LP.Effect>, es: List<&2, LP.Effect>) -> List<&2, LP.Effect>:
  match es:
    case []:
      eds
    case hd <> +tl:
      rest = edits.before(eds, tl)
      before.one(hd, eds, tl, rest)

# the files the members' moves rewrite, written after every source the lock
# planner writes, since they hold its moves too, and ahead of the lock, unless
# the plan refuses
def edits.put(refuses: Bool, eds: List<&2, LP.Effect>, pl: LP.Plan) -> LP.Plan:
  match refuses:
    case True{}:
      pl
    case False{}:
      LP.Plan{es, outcome} = pl
      LP.Plan{edits.before(eds, es), outcome}

# a reason when there is one, the planner's otherwise
def why.or(+why: String, own: String) -> String:
  Bool.pick(String, String.is_empty(why), own, why)

# why a line is left naming what a member no longer has, "" for none
def why.stale(back: Back, world: LW.World) -> String:
  match back:
    case Alone{}:
      ""
    case Back{_book, _spec, _fs, lock}:
      Mv.stale.world(lock, world)

# a refused upgrade that leaves such a line, one of a member `--package` did
# not choose, says so and names the upgrade that moves it, in place of the
# lock planner's reason. Its effects are as they were.
def left.why(back: Back, world: LW.World, pl: LP.Plan) -> LP.Plan:
  LP.Plan{es, outcome} = pl
  match outcome:
    case LP.Success{}:
      LP.Plan{es, LP.Success{}}
    case LP.Refused{why}:
      LP.Plan{es, LP.Refused{why.or(why.stale(back, world), why)}}

def plan.up(got: Up, +back: Back) -> LP.Plan:
  Up{+w2, eds} = got
  left.why(back, w2, edits.put(LP.refuses(w2), eds, plan.back(LP.plan(w2), writes(back, LP.ledger.next(w2)))))

# a plain lock's plan, once it is known whether a line is stale
def plan.plain(fine: Bool, +why: String, +world: LW.World) -> LP.Plan:
  match fine:
    case True{}:
      LP.plan(world)
    case False{}:
      refused(why)

# what `ez lock` runs at a workspace root, under `--upgrade` or not
def plan.at(up: Bool, +back: Back, +world: LW.World) -> LP.Plan:
  match up:
    case True{}:
      match back:
        case Alone{}:
          LP.plan(world)
        case Back{+book, +spec, +fs, +lock}:
          plan.up(up.of(book, fs, lock, world), Back{book, spec, fs, lock})
    case False{}:
      match back:
        case Alone{}:
          LP.plan(world)
        case Back{_book, _spec, _fs, +lock}:
          +why = Mv.stale.world(lock, world)
          plan.plain(String.is_empty(why), why, world)

# what `ez lock` runs: for a project of its own, the plan the lock planner
# makes; at a workspace root, the plan it makes on the joint ledger, with,
# under `--upgrade`, every moved member's import lines rewritten and every
# ledger the upgrade changed written back in place of the joint one. A plain
# lock writes no ledger, so its plan is as it was, unless a line names a
# moved member's old hash, which it refuses.
def plan(back: Back, +world: LW.World) -> LP.Plan:
  match back:
    case Alone{}:
      LP.plan(world)
    case Back{+book, +spec, +fs, +lock}:
      plan.at(LW.args.upgrade(world), Back{book, spec, fs, lock}, world)

# the step a plain lock takes, once it is known whether a line is stale
def step.plain(fine: Bool, +why: String, +world: LW.World) -> LP.Step:
  match fine:
    case True{}:
      LP.step(world)
    case False{}:
      LP.Run{refused(why)}

# the lock planner's step on the World `ez lock` plans on: its questions, or
# its plan. A plain lock with a stale line asks nothing and refuses.
def step(+back: Back, +world: LW.World) -> LP.Step:
  +why = stale(back, world)
  step.plain(String.is_empty(why), why, plans.on(back, world))

# `step.plain` from the names the listing gives
def step.plain.fronted(fine: Bool, +why: String, +fr: LP.Fronts, +world: LW.World) -> LP.Step:
  match fine:
    case True{}:
      LP.step.fronted(fr, world)
    case False{}:
      LP.Run{refused(why)}

# `step` for an interpreter that holds the names of the World's listing
# (laws/LockReadsNamesOnce.bend). An upgrade plans on files it rewrites, and
# reads them again.
def step.at(up: Bool, +fr: LP.Fronts, +back: Back, +world: LW.World) -> LP.Step:
  match up:
    case True{}:
      step(back, world)
    case False{}:
      +why = stale(back, world)
      step.plain.fronted(String.is_empty(why), why, fr, world)

# a workspace root's step from those names, when the World holds any
def step.named(names: Maybe<&2, LP.Fronts>, +back: Back, +world: LW.World) -> LP.Step:
  match names:
    case None{}:
      step(back, world)
    case Some{fr}:
      step.at(LW.args.upgrade(world), fr, back, world)

# the same step, from answers whose checks are not made again. A workspace
# root's goes over the World alone.
def step.heard(back: Back, hw: H.World) -> LP.Step:
  match back:
    case Alone{}:
      H.step.fronted(hw)
    case Back{book, spec, fs, lock}:
      H.World{args, ledger, listing, names, _read, hs, ups} = hw
      step.named(names, Back{book, spec, fs, lock}, LW.World{args, ledger, listing, H.replies(hs), ups})

# the plan the interpreter runs when a step says to run one: that plan, which
# is the command's own for a project of its own (laws/StepRunsThePlan.bend).
# At a workspace root an upgrade also writes back every ledger it moved, so
# its plan is made here.
def ran(back: Back, pl: LP.Plan, +world: LW.World) -> LP.Plan:
  match back:
    case Alone{}:
      pl
    case Back{+book, +spec, +fs, +lock}:
      plan(Back{book, spec, fs, lock}, world)

# the World an upgrade plans on, made of what was kept
def kept.world(kp: Kept, world: LW.World) -> LW.World:
  match kp:
    case Unkept{}:
      world
    case Kept{+jj, files, seeds, _edits}:
      LW.World{args, ledger, _listing, replies, ups} = world
      LW.World{args, J.joint.book(jj, ledger), LW.Listed{files}, List.append(&2, LW.Reply, replies, seeds), ups}

# the same World, with its answers as they were heard
def kept.heard(kp: Kept, hw: H.World) -> H.World:
  match kp:
    case Unkept{}:
      hw
    case Kept{+jj, files, seeds, _edits}:
      H.World{args, ledger, _listing, _names, _read, hs, ups} = hw
      H.world.bare(args, J.joint.book(jj, ledger), LW.Listed{files}, List.append(&2, H.Heard, hs, H.all(seeds)), ups)

# the World `ez lock` plans on, from what was kept
def plans.kept(kp: Kept, back: Back, +world: LW.World) -> LW.World:
  match kp:
    case Unkept{}:
      plans.on(back, world)
    case Kept{jj, files, seeds, edits}:
      kept.world(Kept{jj, files, seeds, edits}, world)

# the step of a round, from what was kept
def step.kept(kp: Kept, back: Back, hw: H.World) -> LP.Step:
  match kp:
    case Unkept{}:
      step.heard(back, hw)
    case Kept{jj, files, seeds, edits}:
      H.step.fronted(kept.heard(Kept{jj, files, seeds, edits}, hw))

# an upgrade's plan from the step's own, which is the lock planner's on the
# World kept: the ledgers written back in place of the joint one, behind the
# files rewritten
def ran.up(back: Back, +pl: LP.Plan, eds: List<&2, LP.Effect>, +w2: LW.World) -> LP.Plan:
  match back:
    case Alone{}:
      pl
    case Back{+book, +spec, +fs, +lock}:
      left.why(Back{book, spec, fs, lock}, w2,
        edits.put(R.refuses(pl), eds, plan.back(pl, writes(Back{book, spec, fs, lock}, LP.ledger.next(w2)))))

# the plan the interpreter runs, from what was kept
def ran.kept(kp: Kept, back: Back, pl: LP.Plan, +world: LW.World) -> LP.Plan:
  match kp:
    case Unkept{}:
      ran(back, pl, world)
    case Kept{jj, files, seeds, +edits}:
      ran.up(back, pl, edits, kept.world(Kept{jj, files, seeds, []}, world))

# ---------------------------------------------------------------------------
# where the rounds begin

# what `ez lock` goes round on: what it writes back, and the World
type Begin is Data:
  Begin{back: Back, world: LW.World}

def begin.back(bg: Begin) -> Back:
  Begin{back, _world} = bg
  back

def begin.world(bg: Begin) -> LW.World:
  Begin{_back, world} = bg
  world

# a plain lock with no stale line writes no ledger back, and reads nothing
# from a source that imports no package
def begin.plain(fine: Bool, back: Back, world: LW.World) -> Begin:
  match fine:
    case True{}:
      Begin{Alone{}, LP.world.sift(world)}
    case False{}:
      Begin{back, world}

def begin.at(up: Bool, +back: Back, +world: LW.World) -> Begin:
  match up:
    case True{}:
      Begin{back, world}
    case False{}:
      begin.plain(String.is_empty(stale(back, world)), back, world)

# what the rounds of `ez lock` begin with. Every round reads the imports of
# every source in the World again, and most of a project's sources import only
# each other, so a plain lock leaves those out once, before the first round.
# Each round then takes the step it would have taken on all of them
# (laws/PlainLockReadsImporters.bend). An upgrade rewrites import lines, and
# begins with every source.
def begin(+back: Back, +world: LW.World) -> Begin:
  begin.at(LW.args.upgrade(world), back, world)
