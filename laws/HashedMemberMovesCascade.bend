# A member whose ledger gives neither is imported by its `0x` hash. A plain
# `ez lock` refuses, asking nothing and writing nothing, when an import line
# names the hash the lock being rewritten records for a member whose hash
# has since moved, and names `ez lock --upgrade --package <name>`. That
# upgrade rewrites every such line as laws/UpgradeRewritesImports.bend and
# laws/RewriteKeepsOtherLines.bend rewrite a moved dependency's, and moves
# in turn every member imported by hash whose files it rewrote, until no
# import line names a moved member's old hash.
#
# Every file an upgrade rewrites counts, for whatever reason it is rewritten.
# The upgrade moves dependencies too, and a member whose files hold an import
# line of one has another hash before any line naming a member is rewritten.
# So when such a move rewrites a line of a member's package, the rounds begin
# from the files as the dependencies' moves leave them, weighed against the
# members as they were before; an import of a member's hash, the lock's
# recorded one or the one it had when the upgrade began, is rewritten; and the
# lock records each member as the upgrade leaves it. A file both kinds of
# move rewrite is written with both, after every write the lock planner makes
# and ahead of the lock.
#
# What is not proved is that the members a round walks are the only members a
# move can reach, and that moves rewriting no line of a member's package
# leave every member's hash (trusted in src/ws/up.bend, `felt`). The laws say
# what a round does, not that the rounds reach a fixed point: the fuel is one
# round for every hash the lock and the ledger record.
#
# also rests on: laws/WorkspaceUpgradeRefusalWritesNothing.bend,
# laws/WorkspaceUpgradeWritesJointLock.bend
import Base
import ../src/pkg/pkg.bend as K
import ../src/ledger/upgrade.bend as U
import ../src/lock/plan.bend as P
import ../src/lock/world.bend as W
import ../src/lock/book.bend as Book
import ../src/ws/workspace.bend as WWorkspace
import ../src/ws/joint.bend as J
import ../src/ws/up.bend as UUp
import ../src/ws/moved.bend as Mv
import ../src/add/moves.bend as Mvs

# ---------------------------------------------------------------------------
# a member imported by its hash, once it moved
# (laws/HashedMemberMovesCascade.bend)

# LAW: a plain lock at a workspace root with a committed line naming the hash
# the lock being rewritten records for a member that has moved since refuses
# with why, writing nothing
law stale_plain_refuses:
  for +book: Book.Book
  for +spec: WWorkspace.Spec
  for +fs: List<&2, J.Found>
  for +lock: String
  for +world: W.World
  for +why: String
  for ev: {W.args.upgrade(world) == False{} : Bool}
  for ew: {Mv.stale.world(lock, world) == why : String}
  for en: {String.is_empty(why) == False{} : Bool}
  {UUp.plan(UUp.Back{book, spec, fs, lock}, world) == P.Plan{[], P.Refused{why}} : P.Plan}

# LAW: and it asks nothing first
law stale_plain_asks_nothing:
  for +book: Book.Book
  for +spec: WWorkspace.Spec
  for +fs: List<&2, J.Found>
  for +lock: String
  for +world: W.World
  for +why: String
  for ev: {W.args.upgrade(world) == False{} : Bool}
  for ew: {Mv.stale.world(lock, world) == why : String}
  for en: {String.is_empty(why) == False{} : Bool}
  {UUp.step(UUp.Back{book, spec, fs, lock}, world) == P.Run{P.Plan{[], P.Refused{why}}} : P.Step}

# LAW: a file whose line names a moved member's recorded hash is the one the
# refusal names, with the member and the upgrade that rewrites the line
law stale_names_upgrade:
  for +name: String
  for +old: String
  for +new: String
  for rest: List<&2, Mv.Shift>
  for +at: String
  for +text: String
  for eh: {String.eq(U.reimport.many([U.Swap{old, new}], text), text) == False{} : Bool}
  {Mv.stale.moves(Mv.Shift{name, old, new} <> rest, at, text)
    == "ez: " ++ at ++ " imports workspace member " ++ name ++ " " ++ Mv.stale.by(old) ++
      ", and the member is " ++ new ++ " now; ez lock --upgrade --package " ++ name ++ " rewrites the import" : String}

# LAW: and a move no line of the file names is passed over
law stale_skips_move:
  for +name: String
  for +old: String
  for +new: String
  for +rest: List<&2, Mv.Shift>
  for +at: String
  for +text: String
  for eh: {String.eq(U.reimport.many([U.Swap{old, new}], text), text) == True{} : Bool}
  {Mv.stale.moves(Mv.Shift{name, old, new} <> rest, at, text) == Mv.stale.moves(rest, at, text) : String}

# LAW: the first committed file that names a moved member's recorded hash
# stops the lock
law stale_first_file:
  for +ms: List<&2, Mv.Shift>
  for +at: String
  for +text: String
  for +tl: List<&2, K.Source>
  for +why: String
  for eh: {Mv.stale.moves(ms, at, text) == why : String}
  for en: {String.is_empty(why) == False{} : Bool}
  {Mv.stale(ms, K.Source{at, text} <> tl) == why : String}

# LAW: and a file that names none is passed over
law stale_skips_file:
  for +ms: List<&2, Mv.Shift>
  for +at: String
  for +text: String
  for +tl: List<&2, K.Source>
  for eh: {Mv.stale.moves(ms, at, text) == "" : String}
  {Mv.stale(ms, K.Source{at, text} <> tl) == Mv.stale(ms, tl) : String}

# LAW: a member the lock records moves when its hash is not the one the lock
# records and it is chosen: every member for a plain lock and for an upgrade
# with no `--package`, the one named otherwise
law move_chosen:
  for +path: String
  for +name: String
  for +new: String
  for +base: String
  for +old: String
  for +only: String
  for +rest: List<&2, Mv.Shift>
  for eo: {String.eq(new, old) == False{} : Bool}
  for ec: {U.chosen(only, name) == True{} : Bool}
  {Mv.move.found(Some{Mv.Held{path, name, new}}, base, old, only, rest) == Mv.Shift{name, old, new} <> rest
    : List<&2, Mv.Shift>}

# LAW: and so does one that is not chosen once the upgrade rewrote its files,
# which moved its hash from the one it had before any line was rewritten
law move_rewritten:
  for +path: String
  for +name: String
  for +new: String
  for +base: String
  for +old: String
  for +only: String
  for +rest: List<&2, Mv.Shift>
  for eo: {String.eq(new, old) == False{} : Bool}
  for ec: {U.chosen(only, name) == False{} : Bool}
  for eb: {String.eq(new, base) == False{} : Bool}
  {Mv.move.found(Some{Mv.Held{path, name, new}}, base, old, only, rest) == Mv.Shift{name, old, new} <> rest
    : List<&2, Mv.Shift>}

# LAW: a member whose hash is the one the lock records does not move
law move_same:
  for +path: String
  for +name: String
  for +new: String
  for +base: String
  for +old: String
  for +only: String
  for +rest: List<&2, Mv.Shift>
  for eo: {String.eq(new, old) == True{} : Bool}
  {Mv.move.found(Some{Mv.Held{path, name, new}}, base, old, only, rest) == rest : List<&2, Mv.Shift>}

# LAW: nor does one not chosen whose files the upgrade did not rewrite
law move_untouched:
  for +path: String
  for +name: String
  for +new: String
  for +base: String
  for +old: String
  for +only: String
  for +rest: List<&2, Mv.Shift>
  for ec: {U.chosen(only, name) == False{} : Bool}
  for eb: {String.eq(new, base) == True{} : Bool}
  {Mv.move.found(Some{Mv.Held{path, name, new}}, base, old, only, rest) == rest : List<&2, Mv.Shift>}

# LAW: a round of the upgrade rewrites every committed line naming a moved
# member's recorded hash, as an upgrade rewrites a moved dependency's
# (`U.reimport.many`, laws/UpgradeRewritesImports.bend,
# laws/RewriteKeepsOtherLines.bend), from the files as they were
law rewrite_reimports:
  for +ss: List<&2, U.Swap>
  for +at: String
  for +text: String
  for +tl: List<&2, K.Source>
  for project: {String.starts_with(at, ".ez/") == False{} : Bool}
  {Mv.rewrite(ss, K.Source{at, text} <> tl) == K.Source{at, U.reimport.many(ss, text)} <> Mv.rewrite(ss, tl)
    : List<&2, K.Source>}

# LAW: and walks every member again over them, for the moves the next round
# makes
law round_walks_again:
  for +book: Book.Book
  for +fs: List<&2, J.Found>
  for +files: List<&2, K.Source>
  for +old: List<&2, Mv.Held>
  for +base: List<&2, Mv.Held>
  for +only: String
  for +ms: List<&2, Mv.Shift>
  {Mv.round(Mv.Ctx{book, fs, files, old, base, only}, ms)
    == Mv.moves(old, Mv.now(J.joint(book, fs, Mv.rewrite(Mv.swaps(ms), files))), base, only)
    : List<&2, Mv.Shift>}

# LAW: the rounds stop at the first that moves no member further
law cascade_stops:
  for fuel: Nat
  for +ctx: Mv.Ctx
  for +ms: List<&2, Mv.Shift>
  for es: {Mv.moves.eq(ms, Mv.round(ctx, ms)) == True{} : Bool}
  {Mv.cascade.go((1n + fuel : Nat), ctx, ms) == ms : List<&2, Mv.Shift>}

# LAW: and go on from one that does
law cascade_goes_on:
  for fuel: Nat
  for +ctx: Mv.Ctx
  for +ms: List<&2, Mv.Shift>
  for es: {Mv.moves.eq(ms, Mv.round(ctx, ms)) == False{} : Bool}
  {Mv.cascade.go((1n + fuel : Nat), ctx, ms) == Mv.cascade.go(fuel, ctx, Mv.round(ctx, ms)) : List<&2, Mv.Shift>}

# LAW: the files an upgrade's rounds begin from are each committed file as
# the upgrade's moves of its dependencies leave it
law after_rewrites:
  for +es: U.Swap
  for +more: List<&2, U.Swap>
  for +at: String
  for +text: String
  for +tl: List<&2, K.Source>
  {Mv.after(es <> more, K.Source{at, text} <> tl)
    == K.Source{at, Mvs.next(at, es <> more, text)} <> Mv.after.all(es <> more, tl) : List<&2, K.Source>}

# LAW: and as they are when no dependency moves
law after_still:
  for +fs: List<&2, K.Source>
  {Mv.after([], fs) == fs : List<&2, K.Source>}

# LAW: the members an upgrade moves are the rounds' from the moves of the
# members as the dependencies' moves leave them, weighed against the members
# as the ledger had them, from everything an import may name for a member
# (laws/MemberVersionMovesImports.bend)
law cascade_from_moved:
  for +es: List<&2, U.Swap>
  for +book: Book.Book
  for +fs: List<&2, J.Found>
  for +lock: String
  for +world: W.World
  {UUp.cascaded(es, book, fs, lock, world)
    == Mv.cascade.from(
      Mv.Ctx{book, fs, Mv.after(es, UUp.files.of(world)),
        Mv.old.of(lock, W.ledger.of(world), UUp.files.of(world)), Mv.now.ledger(W.ledger.of(world)),
        W.args.only(world)},
      Mv.moves(Mv.old.of(lock, W.ledger.of(world), UUp.files.of(world)),
        Mv.now(J.joint(book, fs, Mv.after(es, UUp.files.of(world)))), Mv.now.ledger(W.ledger.of(world)),
        W.args.only(world))) : List<&2, Mv.Shift>}

# LAW: a line of a text that a dependency's move rewrites is found
law line_rewritten:
  for +es: List<&2, U.Swap>
  for +text: String
  for +tl: List<&2, String>
  for e: {String.eq(U.reimport.many(es, text), text) == False{} : Bool}
  {Mv.rewrites(es, text <> tl) == True{} : Bool}

# LAW: whatever text of the list holds it
law line_rewritten_later:
  for +es: List<&2, U.Swap>
  for +text: String
  for +tl: List<&2, String>
  for e: {Mv.rewrites(es, tl) == True{} : Bool}
  {Mv.rewrites(es, text <> tl) == True{} : Bool}

# LAW: the texts looked through are every file of every member's package
law texts_of_members:
  for +ask: W.Ask
  for +how: W.How
  for +manifest: String
  for +srcs: List<&2, String>
  for +tl: List<&2, W.Reply>
  {Mv.texts(W.Reply{ask, W.Got{how, manifest, srcs}} <> tl) == List.append(&2, String, srcs, Mv.texts(tl))
    : List<&2, String>}

# LAW: dependencies' moves that rewrite a line of a member's package are the
# ones the members are worked out again for
law felt_members:
  for +es: List<&2, U.Swap>
  for +jj: J.Joint
  for +files: List<&2, W.Source>
  for +seeds: List<&2, W.Reply>
  for +eds: List<&2, P.Effect>
  for e: {Mv.rewrites(es, Mv.texts(seeds)) == True{} : Bool}
  {UUp.felt(es, UUp.Kept{jj, files, seeds, eds}) == es : List<&2, U.Swap>}

# LAW: and so is every one when a member moves already, so that the files its
# move writes hold theirs
law felt_standing:
  for +es: List<&2, U.Swap>
  for +jj: J.Joint
  for +files: List<&2, W.Source>
  for +seeds: List<&2, W.Reply>
  for +ed: P.Effect
  for +eds: List<&2, P.Effect>
  {UUp.felt(es, UUp.Kept{jj, files, seeds, ed <> eds}) == es : List<&2, U.Swap>}

# LAW: an upgrade at a workspace root plans on the joint ledger and the
# answers for its members made over the committed files as both kinds of move
# leave them, and on the files rewritten with the members' moves, which the
# planner rewrites with the dependencies'
law up_plans_moved:
  for +book: Book.Book
  for spec: WWorkspace.Spec
  for +fs: List<&2, J.Found>
  for +lock: String
  for +world: W.World
  for +es: List<&2, U.Swap>
  for ev: {W.args.upgrade(world) == True{} : Bool}
  for ef: {UUp.felt(UUp.moves.up(world), UUp.keep([], book, fs, lock, world)) == es : List<&2, U.Swap>}
  {UUp.plans.on(UUp.Back{book, spec, fs, lock}, world)
    == Mv.world.moved(
      J.joint(book, fs, Mv.rewrite(Mv.swaps(UUp.cascaded(es, book, fs, lock, world)),
        Mv.after(es, UUp.files.of(world)))),
      fs,
      Mv.rewrite(Mv.swaps(UUp.cascaded(es, book, fs, lock, world)), UUp.files.of(world)),
      Mv.rewrite(Mv.swaps(UUp.cascaded(es, book, fs, lock, world)), Mv.after(es, UUp.files.of(world))),
      world) : W.World}

# whether no effect of a list writes the lock
def unlocked(es: List<&2, P.Effect>) -> Bool:
  match es:
    case []:
      True{}
    case P.Write{at, _text} <> tl:
      Bool.and(Bool.not(String.eq(at, P.lockfile())), unlocked(tl))
    case _hd <> tl:
      unlocked(tl)

# LAW: the files the members' moves write are written after every write the
# lock planner makes, so none of its writes of one of them stands, and ahead
# of the lock
law members_written_last:
  for +eds: List<&2, P.Effect>
  for +front: List<&2, P.Effect>
  for +text: String
  for +e: {unlocked(front) == True{} : Bool}
  {UUp.edits.before(eds, List.append(&2, P.Effect, front, [P.Write{P.lockfile(), text}]))
    == List.append(&2, P.Effect, front, List.append(&2, P.Effect, eds, [P.Write{P.lockfile(), text}]))
    : List<&2, P.Effect>}

# LAW: and writes every committed file a move changes, with its lines
# rewritten
law edits_write_changed:
  for +ss: List<&2, U.Swap>
  for +at: String
  for +text: String
  for +tl: List<&2, K.Source>
  for project: {String.starts_with(at, ".ez/") == False{} : Bool}
  for ec: {String.eq(U.reimport.many(ss, text), text) == False{} : Bool}
  for el: {String.eq(at, P.lockfile()) == False{} : Bool}
  {Mv.edits(ss, K.Source{at, text} <> tl) == P.Write{at, U.reimport.many(ss, text)} <> Mv.edits(ss, tl)
    : List<&2, P.Effect>}

# LAW: and none it leaves as it was
law edits_skip_unchanged:
  for +ss: List<&2, U.Swap>
  for +at: String
  for +text: String
  for +tl: List<&2, K.Source>
  for project: {String.starts_with(at, ".ez/") == False{} : Bool}
  for ec: {String.eq(U.reimport.many(ss, text), text) == True{} : Bool}
  {Mv.edits(ss, K.Source{at, text} <> tl) == Mv.edits(ss, tl) : List<&2, P.Effect>}
