# proofs of laws/WorkspaceUpgradeKeptOnce.bend
import Base
import ../src/lock/world.bend as W
import ../src/lock/up.bend as Up
import ../src/lock/plan.bend as P
import ../src/lock/heard.bend as H
import ../src/lock/book.bend as Book
import ../src/lock/lock.bend as L
import ../src/relock/relock.bend as R
import ../src/pkg/pkg.bend as K
import ../src/check/str.bend as Str
import ../src/check/eq.bend as Eq
import ../src/ledger/upgrade.bend as Led
import ../laws/RewriteKeepsOtherLines.bend as Lines
import ../src/ledger/manifest.bend as M
import ../src/ws/workspace.bend as WS
import ../src/ws/joint.bend as J
import ../src/ws/moved.bend as Mv
import ../src/add/moves.bend as Mvs
import ../src/ws/up.bend as U
import ../src/versions/said.bend as Said
import ../src/versions/versions.bend as V
import ../src/lock/along.bend as Al
import ./LockChecksTreesOnce.bend as Once
import ./StepRunsThePlan.bend as Runs
import ../laws/LockChecksTreesOnce.bend as Heard
import ../laws/StepRunsThePlan.bend as Steps
import ../laws/WorkspaceUpgradeKeptOnce.bend as Laws
import ../laws/LockReadsNamesOnce.bend as Once2
import ./LockReadsNamesOnce.bend as POnce2

# LAW: what a round keeps reads the World's files, whatever else it holds
law round_reads_files:
  for same: Bool
  for +ms: List<&2, Mv.Shift>
  for goon: Unit -> List<&2, Mv.Shift>
  for +jj: J.Joint
  for +es: List<&2, Led.Swap>
  for +book: Book.Book
  for +fs: List<&2, J.Found>
  for +args: W.Args
  for +led: Maybe<&2, Book.Book>
  for +listing: W.Listing
  for rs: List<&2, W.Reply>
  for rs2: List<&2, W.Reply>
  for us: List<&2, Up.Reply>
  for us2: List<&2, Up.Reply>
  {U.keep.round(same, ms, goon, jj, es, book, fs, W.World{args, led, listing, rs, us})
    == U.keep.round(same, ms, goon, jj, es, book, fs, W.World{args, led, listing, rs2, us2}) : U.Kept}

def round_reads_files(
  same,
  _ms,
  _goon,
  _jj,
  _es,
  _book,
  _fs,
  _args,
  _led,
  _listing,
  _rs,
  _rs2,
  _us,
  _us2
):
  match same:
    case True{}:
      {==}
    case False{}:
      {==}

# LAW: and so does what is kept from the first moves
law first_reads_files:
  for first: List<&2, Mv.Shift>
  for cx: Mv.Ctx
  for +jj: J.Joint
  for +es: List<&2, Led.Swap>
  for +book: Book.Book
  for +fs: List<&2, J.Found>
  for +args: W.Args
  for +led: Maybe<&2, Book.Book>
  for +listing: W.Listing
  for +rs: List<&2, W.Reply>
  for +rs2: List<&2, W.Reply>
  for +us: List<&2, Up.Reply>
  for +us2: List<&2, Up.Reply>
  {U.keep.first(first, cx, jj, es, book, fs, W.World{args, led, listing, rs, us})
    == U.keep.first(first, cx, jj, es, book, fs, W.World{args, led, listing, rs2, us2}) : U.Kept}

def first_reads_files(first, cx, _jj, es, book, fs, args, led, listing, rs, rs2, us, us2):
  match first:
    case []:
      {==}
    case +h <> +t:
      match cx:
        case Mv.Ctx{+bk, +fd, +fl, +old, +base, +only}:
          +ms : List<&2, Mv.Shift> = h <> t
          +jj1 = J.joint(bk, fd, Mv.rewrite(Mv.swaps(ms), fl))
          +next = Mv.moves(old, Mv.now(jj1), base, only)
          round_reads_files(Mv.moves.eq(ms, next), ms,
            _u => Mv.cascade.go(List.length(&2, Mv.Held, old), Mv.Ctx{bk, fd, fl, old, base, only}, next), jj1, es,
            book, fs, args, led, listing, rs, rs2, us, us2)

def Laws.kept_reads_args_and_files(back, args, led, listing, rs, rs2, us, us2):
  match back:
    case U.Alone{}:
      {==}
    case U.Back{+book, _spec, +fs, +lock}:
      match args:
        case W.Args{up, +only, +here}:
          match up:
            case False{}:
              {==}
            case True{}:
              +files = J.files(listing)
              +base = Mv.now.ledger(led)
              +old = Mv.old.of(lock, led, files)
              +left = J.joint(book, fs, files)
              first_reads_files(Mv.moves(old, Mv.now(left), base, only), Mv.Ctx{book, fs, files, old, base, only},
                left, [], book, fs, W.Args{True{}, only, here}, led, listing, rs, rs2, us, us2)

# LAW: what was kept before any dependency moved, made again for moves or not,
# is what is kept with them
law renewed_at_kept:
  for es: List<&2, Led.Swap>
  for +back: U.Back
  for +world: W.World
  {U.renewed.at(es, U.kept.begin(back, world), back, world) == U.kept.with(es, back, world) : U.Kept}

def renewed_at_kept(es, _back, _world):
  match es:
    case []:
      {==}
    case _h <> _t:
      {==}

def Laws.renewed_is_kept(back, args, led, listing, rs, rs2, us, us2):
  +one : W.World = W.World{args, led, listing, rs, us}
  +two : W.World = W.World{args, led, listing, rs2, us2}
  Equal.trans(U.Kept, U.renewed(U.kept.begin(back, one), back, two), U.renewed(U.kept.begin(back, two), back, two),
    U.kept(back, two),
    Equal.cong(U.Kept, U.Kept, kp => U.renewed(kp, back, two), U.kept.begin(back, one), U.kept.begin(back, two),
      Laws.kept_reads_args_and_files(back, args, led, listing, rs, rs2, us, us2)),
    renewed_at_kept(U.felt(U.moves.up(two), U.kept.begin(back, two)), back, two))

# ---------------------------------------------------------------------------
# no member moves

# LAW: no line of any list is named by no move
law none_named:
  for ls: List<&2, String>
  {Lines.names.none.all([], ls) == True{} : Bool}

def none_named(ls):
  match ls:
    case []:
      {==}
    case _h <> t:
      none_named(t)

# LAW: rewriting no move leaves a text as it was
law text_still:
  for +text: String
  {Led.reimport.many([], text) == text : String}

def text_still(text):
  Lines.rewrite_nothing_named([], text, none_named(String.lines(text)))

# LAW: whether or not it is under `.ez/`
law next_still:
  for laid: Bool
  for +text: String
  {Mvs.next.at(laid, [], text) == text : String}

def next_still(laid, text):
  match laid:
    case True{}:
      {==}
    case False{}:
      text_still(text)

# LAW: and every file
law files_still:
  for fs: List<&2, K.Source>
  {Mv.rewrite([], fs) == fs : List<&2, K.Source>}

def files_still(fs):
  match fs:
    case []:
      {==}
    case K.Source{+at, +text} <> +t:
      %Equal.sym(String, Mvs.next(at, [], text), text, next_still(String.starts_with(at, ".ez/"), text))
        : {K.Source{at, _} <> Mv.rewrite([], t) == K.Source{at, text} <> t : List<&2, K.Source>}
      Equal.cong(List<&2, K.Source>, List<&2, K.Source>, xs => K.Source{at, text} <> xs, Mv.rewrite([], t), t,
        files_still(t))

# LAW: so there is no file to write
law no_edits:
  for fs: List<&2, K.Source>
  {Mv.edits([], fs) == [] : List<&2, P.Effect>}

def no_edits(fs):
  match fs:
    case []:
      {==}
    case K.Source{+at, +text} <> +t:
      %Equal.sym(String, Mvs.next(at, [], text), text, next_still(String.starts_with(at, ".ez/"), text))
        : {Mv.edit.put(Bool.not(String.eq(_, text)), at, _, Mv.edits([], t)) == [] : List<&2, P.Effect>}
      %Equal.sym(Bool, String.eq(text, text), True{}, Eq.string_eq_self(text))
        : {Mv.edit.put(Bool.not(_), at, text, Mv.edits([], t)) == [] : List<&2, P.Effect>}
      no_edits(t)

# LAW: with no member moving over the files, a round of the cascade moves
# none, so the cascade ends where it starts
law cascade_still:
  for fuel: Nat
  for +book: Book.Book
  for +fs: List<&2, J.Found>
  for +files: List<&2, K.Source>
  for +old: List<&2, Mv.Held>
  for +base: List<&2, Mv.Held>
  for +only: String
  for +e: {Mv.moves(old, Mv.now(J.joint(book, fs, files)), base, only) == [] : List<&2, Mv.Shift>}
  {Mv.cascade.go(fuel, Mv.Ctx{book, fs, files, old, base, only}, []) == [] : List<&2, Mv.Shift>}

def cascade_still(fuel, book, fs, files, old, base, only, e):
  match fuel:
    case 0n:
      {==}
    case 1n+f:
      +cx : Mv.Ctx = Mv.Ctx{book, fs, files, old, base, only}
      %Equal.sym(List<&2, K.Source>, Mv.rewrite([], files), files, files_still(files))
        : {Mv.cascade.pick(Mv.moves.eq([], Mv.moves(old, Mv.now(J.joint(book, fs, _)), base, only)), [],
          _u => Mv.cascade.go(f, cx, Mv.moves(old, Mv.now(J.joint(book, fs, _)), base, only))) == []
          : List<&2, Mv.Shift>}
      %Equal.sym(List<&2, Mv.Shift>, Mv.moves(old, Mv.now(J.joint(book, fs, files)), base, only), [], e)
        : {Mv.cascade.pick(Mv.moves.eq([], _), [], _u => Mv.cascade.go(f, cx, _)) == [] : List<&2, Mv.Shift>}
      {==}

# LAW: what a round keeps is what the cascade's moves make from that round on
law round_is_cascade:
  for same: Bool
  for +ms: List<&2, Mv.Shift>
  for goon: Unit -> List<&2, Mv.Shift>
  for +es: List<&2, Led.Swap>
  for +book: Book.Book
  for +fs: List<&2, J.Found>
  for +world: W.World
  {U.keep.round(same, ms, goon, J.joint(book, fs, Mv.rewrite(Mv.swaps(ms), Mv.after(es, U.files.of(world)))),
      es, book, fs, world)
    == U.keep.moves(Mv.cascade.pick(same, ms, goon), es, book, fs, world) : U.Kept}

def round_is_cascade(same, _ms, _goon, _es, _book, _fs, _world):
  match same:
    case True{}:
      {==}
    case False{}:
      {==}

# LAW: what an upgrade keeps once it knows the first moves is what the
# cascade's moves make
law first_is_cascade:
  for first: List<&2, Mv.Shift>
  for +es: List<&2, Led.Swap>
  for +book: Book.Book
  for +fs: List<&2, J.Found>
  for +old: List<&2, Mv.Held>
  for +base: List<&2, Mv.Held>
  for +only: String
  for +world: W.World
  for e: {first == Mv.moves(old, Mv.now(J.joint(book, fs, Mv.after(es, U.files.of(world)))), base, only)
    : List<&2, Mv.Shift>}
  {U.keep.first(first, Mv.Ctx{book, fs, Mv.after(es, U.files.of(world)), old, base, only},
      J.joint(book, fs, Mv.after(es, U.files.of(world))), es, book, fs, world)
    == U.keep.moves(Mv.cascade.from(Mv.Ctx{book, fs, Mv.after(es, U.files.of(world)), old, base, only}, first),
      es, book, fs, world) : U.Kept}

def first_is_cascade(first, es, book, fs, old, base, only, world, e):
  match first:
    case +h <> +t:
      +done = Mv.after(es, U.files.of(world))
      +ms : List<&2, Mv.Shift> = h <> t
      +next = Mv.moves(old, Mv.now(J.joint(book, fs, Mv.rewrite(Mv.swaps(ms), done))), base, only)
      round_is_cascade(Mv.moves.eq(ms, next), ms,
        _u => Mv.cascade.go(List.length(&2, Mv.Held, old), Mv.Ctx{book, fs, done, old, base, only}, next), es, book, fs,
        world)
    case []:
      +files = U.files.of(world)
      +done = Mv.after(es, files)
      +jj = J.joint(book, fs, done)
      +cx : Mv.Ctx = Mv.Ctx{book, fs, done, old, base, only}
      +none : {Mv.moves(old, Mv.now(jj), base, only) == [] : List<&2, Mv.Shift>} =
        Equal.sym(List<&2, Mv.Shift>, [], Mv.moves(old, Mv.now(jj), base, only), e)
      +still : {Mv.cascade.from(cx, []) == [] : List<&2, Mv.Shift>} =
        cascade_still((1n + List.length(&2, Mv.Held, old) : Nat), book, fs, done, old, base, only, none)
      %Equal.sym(List<&2, Mv.Shift>, Mv.cascade.from(cx, []), [], still)
        : {U.Kept{jj, Mv.sources(files), J.seeds(jj, J.tree(fs, done)), []} == U.keep.moves(_, es, book, fs, world)
          : U.Kept}
      %Equal.sym(List<&2, K.Source>, Mv.rewrite([], done), done, files_still(done))
        : {U.Kept{jj, Mv.sources(files), J.seeds(jj, J.tree(fs, done)), []}
          == U.Kept{J.joint(book, fs, _), Mv.sources(Mv.rewrite([], files)),
            J.seeds(J.joint(book, fs, _), J.tree(fs, _)), Mv.edits([], done)} : U.Kept}
      %Equal.sym(List<&2, K.Source>, Mv.rewrite([], files), files, files_still(files))
        : {U.Kept{jj, Mv.sources(files), J.seeds(jj, J.tree(fs, done)), []}
          == U.Kept{jj, Mv.sources(_), J.seeds(jj, J.tree(fs, done)), Mv.edits([], done)} : U.Kept}
      %Equal.sym(List<&2, P.Effect>, Mv.edits([], done), [], no_edits(done))
        : {U.Kept{jj, Mv.sources(files), J.seeds(jj, J.tree(fs, done)), []}
          == U.Kept{jj, Mv.sources(files), J.seeds(jj, J.tree(fs, done)), _} : U.Kept}
      {==}

# LAW: the members an upgrade moves are the rounds' from the moves over the
# files as the dependencies' moves leave them
law cascaded_from:
  for +es: List<&2, Led.Swap>
  for +book: Book.Book
  for +fs: List<&2, J.Found>
  for +lock: String
  for +world: W.World
  {U.cascaded(es, book, fs, lock, world)
    == Mv.cascade.from(
      Mv.Ctx{book, fs, Mv.after(es, U.files.of(world)), Mv.old.of(lock, W.ledger.of(world), U.files.of(world)),
        Mv.now.ledger(W.ledger.of(world)), W.args.only(world)},
      Mv.moves(Mv.old.of(lock, W.ledger.of(world), U.files.of(world)),
        Mv.now(J.joint(book, fs, Mv.after(es, U.files.of(world)))), Mv.now.ledger(W.ledger.of(world)),
        W.args.only(world))) : List<&2, Mv.Shift>}

def cascaded_from(es, book, fs, lock, world):
  +done = Mv.after(es, U.files.of(world))
  +base = Mv.now.ledger(W.ledger.of(world))
  +old = Mv.old.of(lock, W.ledger.of(world), U.files.of(world))
  +only = W.args.only(world)
  Equal.cong(List<&2, K.Source>, List<&2, Mv.Shift>,
    xs => Mv.cascade.from(Mv.Ctx{book, fs, done, old, base, only},
      Mv.moves(old, Mv.now(J.joint(book, fs, xs)), base, only)),
    Mv.rewrite([], done), done, files_still(done))

def Laws.kept_is_cascade(es, book, fs, lock, world):
  +done = Mv.after(es, U.files.of(world))
  +base = Mv.now.ledger(W.ledger.of(world))
  +old = Mv.old.of(lock, W.ledger.of(world), U.files.of(world))
  +only = W.args.only(world)
  +first = Mv.moves(old, Mv.now(J.joint(book, fs, done)), base, only)
  +cx : Mv.Ctx = Mv.Ctx{book, fs, done, old, base, only}
  %Equal.sym(List<&2, Mv.Shift>, U.cascaded(es, book, fs, lock, world), Mv.cascade.from(cx, first),
    cascaded_from(es, book, fs, lock, world))
    : {U.keep(es, book, fs, lock, world) == U.keep.moves(_, es, book, fs, world) : U.Kept}
  first_is_cascade(first, es, book, fs, old, base, only, world, {==})

# LAW: the World an upgrade keeps is the one it would have made, whatever
# moves
law kept_world:
  for +ms: List<&2, Mv.Shift>
  for +es: List<&2, Led.Swap>
  for +book: Book.Book
  for +fs: List<&2, J.Found>
  for +world: W.World
  {U.kept.world(U.keep.moves(ms, es, book, fs, world), world) == U.up.world(U.up.moves(ms, es, book, fs, world))
    : W.World}

def kept_world(ms, es, book, fs, world):
  match world:
    case W.World{_args, _ledger, _listing, _replies, _ups}:
      {==}

# LAW: and so is the one kept with the dependencies' moves
law kept_up_world:
  for +es: List<&2, Led.Swap>
  for +book: Book.Book
  for +fs: List<&2, J.Found>
  for +lock: String
  for +world: W.World
  {U.kept.world(U.keep(es, book, fs, lock, world), world) == U.up.world(U.up.with(es, book, fs, lock, world)) : W.World}

def kept_up_world(es, book, fs, lock, world):
  +ms = U.cascaded(es, book, fs, lock, world)
  %Equal.sym(U.Kept, U.keep(es, book, fs, lock, world), U.keep.moves(ms, es, book, fs, world),
    Laws.kept_is_cascade(es, book, fs, lock, world))
    : {U.kept.world(_, world) == U.up.world(U.up.with(es, book, fs, lock, world)) : W.World}
  kept_world(ms, es, book, fs, world)

# LAW: kept as a plan's World or read from it, one that was kept is its World
law kept_plans:
  for kp: U.Kept
  for +back: U.Back
  for +world: W.World
  for +w2: W.World
  for n: {U.kept.world(kp, world) == w2 : W.World}
  for u: {U.plans.on(back, world) == w2 : W.World}
  {U.plans.kept(kp, back, world) == U.plans.on(back, world) : W.World}

def kept_plans(kp, back, world, w2, n, u):
  match kp:
    case U.Unkept{}:
      {==}
    case U.Kept{+jj, +files, +seeds, +edits}:
      Equal.trans(W.World, U.kept.world(U.Kept{jj, files, seeds, edits}, world), w2, U.plans.on(back, world), n,
        Equal.sym(W.World, U.plans.on(back, world), w2, u))

def Laws.kept_plans_on(back, world):
  match back:
    case U.Alone{}:
      {==}
    case U.Back{+book, +spec, +fs, +lock}:
      match world:
        case W.World{+args, +ledger, +listing, +replies, +ups}:
          match args:
            case W.Args{up, +only, +here}:
              match up:
                case False{}:
                  {==}
                case True{}:
                  +w : W.World = W.World{W.Args{True{}, only, here}, ledger, listing, replies, ups}
                  +es = U.felt(U.moves.up(w), U.keep([], book, fs, lock, w))
                  kept_plans(U.keep(es, book, fs, lock, w), U.Back{book, spec, fs, lock}, w,
                    U.up.world(U.up.with(es, book, fs, lock, w)), kept_up_world(es, book, fs, lock, w), {==})

# LAW: the answers kept beside a World are its answers with the members'
# after them
law kept_heard:
  for kp: U.Kept
  for hw: H.World
  {H.world(U.kept.heard(kp, hw)) == U.kept.world(kp, H.world(hw)) : W.World}

def kept_heard(kp, hw):
  match kp:
    case U.Unkept{}:
      {==}
    case U.Kept{+jj, +files, +seeds, _edits}:
      match hw:
        case H.World{+args, +ledger, _listing, _names, _sure, +hs, +ups}:
          Equal.cong(List<&2, W.Reply>, W.World,
            xs => W.World{args, J.joint.book(jj, ledger), W.Listed{files}, xs, ups},
            H.replies(List.append(&2, H.Heard, hs, H.all(seeds))), List.append(&2, W.Reply, H.replies(hs), seeds),
            Equal.trans(List<&2, W.Reply>, H.replies(List.append(&2, H.Heard, hs, H.all(seeds))),
              List.append(&2, W.Reply, H.replies(hs), H.replies(H.all(seeds))),
              List.append(&2, W.Reply, H.replies(hs), seeds),
              Once.replies_append(hs, H.all(seeds)),
              Equal.cong(List<&2, W.Reply>, List<&2, W.Reply>, xs => List.append(&2, W.Reply, H.replies(hs), xs),
                H.replies(H.all(seeds)), seeds, Once.all_same(seeds))))

# LAW: the step over answers heard is the lock planner's over the answers
# alone
law heard_step:
  for +hw: H.World
  {H.step(hw) == P.step(H.world(hw)) : P.Step}

def heard_step(hw):
  Equal.trans(P.Step, H.step(hw), H.step.fronted(hw), P.step(H.world(hw)),
    Equal.sym(P.Step, H.step.fronted(hw), H.step(hw), Once2.heard_step_given(hw)),
    Heard.kept_checks_step(U.Alone{}, hw))

# LAW: and so the step over what was kept is the lock planner's on the World
# kept
law kept_heard_step:
  for +kp: U.Kept
  for +hw: H.World
  {H.step(U.kept.heard(kp, hw)) == P.step(U.kept.world(kp, H.world(hw))) : P.Step}

def kept_heard_step(kp, hw):
  Equal.trans(P.Step, H.step(U.kept.heard(kp, hw)), P.step(H.world(U.kept.heard(kp, hw))),
    P.step(U.kept.world(kp, H.world(hw))), heard_step(U.kept.heard(kp, hw)),
    Equal.cong(W.World, P.Step, w => P.step(w), H.world(U.kept.heard(kp, hw)), U.kept.world(kp, H.world(hw)),
      kept_heard(kp, hw)))

# LAW: a round at a workspace root's upgrade, from what was kept
law kept_step_up:
  for +es: List<&2, Led.Swap>
  for +book: Book.Book
  for +fs: List<&2, J.Found>
  for +lock: String
  for +hw: H.World
  {H.step(U.kept.heard(U.keep(es, book, fs, lock, H.world(hw)), hw))
    == P.step(U.up.world(U.up.with(es, book, fs, lock, H.world(hw)))) : P.Step}

def kept_step_up(es, book, fs, lock, hw):
  +kp = U.keep(es, book, fs, lock, H.world(hw))
  Equal.trans(P.Step, H.step(U.kept.heard(kp, hw)), P.step(U.kept.world(kp, H.world(hw))),
    P.step(U.up.world(U.up.with(es, book, fs, lock, H.world(hw)))), kept_heard_step(kp, hw),
    Equal.cong(W.World, P.Step, w => P.step(w), U.kept.world(kp, H.world(hw)),
      U.up.world(U.up.with(es, book, fs, lock, H.world(hw))), kept_up_world(es, book, fs, lock, H.world(hw))))

# LAW: a step from what was kept, whether or not anything was
law kept_step_of:
  for kp: U.Kept
  for +back: U.Back
  for +hw: H.World
  for +st: P.Step
  for n: {H.step(U.kept.heard(kp, hw)) == st : P.Step}
  for u: {U.step(back, H.world(hw)) == st : P.Step}
  for k: {U.step.heard(back, hw) == U.step(back, H.world(hw)) : P.Step}
  {U.step.kept(kp, back, hw) == U.step(back, H.world(hw)) : P.Step}

def kept_step_of(kp, back, hw, st, n, u, k):
  match kp:
    case U.Unkept{}:
      k
    case U.Kept{+jj, +files, +seeds, +edits}:
      +got = U.kept.heard(U.Kept{jj, files, seeds, edits}, hw)
      Equal.trans(P.Step, H.step.fronted(got), H.step(got), U.step(back, H.world(hw)), Once2.heard_step_given(got),
        Equal.trans(P.Step, H.step(got), st, U.step(back, H.world(hw)), n,
          Equal.sym(P.Step, U.step(back, H.world(hw)), st, u)))

def Laws.kept_step(back, hw):
  match back:
    case U.Alone{}:
      Heard.kept_checks_step(U.Alone{}, hw)
    case U.Back{+book, +spec, +fs, +lock}:
      match hw:
        case H.World{+args, +ledger, +listing, +names, sure, +hs, +ups}:
          match args:
            case W.Args{up, +only, +here}:
              match up:
                case False{}:
                  Heard.kept_checks_step(U.Back{book, spec, fs, lock},
                    H.World{W.Args{False{}, only, here}, ledger, listing, names, sure, hs, ups})
                case True{}:
                  +h : H.World = H.World{W.Args{True{}, only, here}, ledger, listing, names, sure, hs, ups}
                  +es = U.felt(U.moves.up(H.world(h)), U.keep([], book, fs, lock, H.world(h)))
                  kept_step_of(U.keep(es, book, fs, lock, H.world(h)), U.Back{book, spec, fs, lock}, h,
                    P.step(U.up.world(U.up.with(es, book, fs, lock, H.world(h)))),
                    kept_step_up(es, book, fs, lock, h), {==},
                    Heard.kept_checks_step(U.Back{book, spec, fs, lock}, h))

# LAW: a plan refuses when what was decided for it is a refusal
law made_refuses:
  for nx: Up.Next
  for cs: List<&2, String>
  for js: List<&2, W.Judged>
  for doc: P.Doc
  {R.refuses(P.made(nx, cs, js, doc)) == P.refuses.doc(doc) : Bool}

def made_refuses(_nx, _cs, _js, doc):
  match doc:
    case P.Doc{_text}:
      {==}
    case P.Stop{_why}:
      {==}

# LAW: and so the plan of a World says whether `ez lock` refuses on it
law plan_refuses:
  for world: W.World
  {R.refuses(P.plan(world)) == P.refuses(world) : Bool}

def plan_refuses(world):
  match world:
    case W.World{+args, +ledger, +listing, +replies, +ups}:
      +nx = W.next(args, ledger, ups)
      made_refuses(nx, P.fetched(W.replies.of(nx, replies)), W.judged.of(nx, replies),
        P.decide(W.inputs.of(nx, listing, replies)))

# LAW: the plan run from what was kept is the upgrade's, whatever moves, once
# the step's plan is the lock planner's on the World kept
law ran_up_same:
  for +pl: P.Plan
  for +ms: List<&2, Mv.Shift>
  for +es: List<&2, Led.Swap>
  for +book: Book.Book
  for +spec: WS.Spec
  for +fs: List<&2, J.Found>
  for +lock: String
  for +world: W.World
  for e: {pl == P.plan(U.up.world(U.up.moves(ms, es, book, fs, world))) : P.Plan}
  {U.ran.kept(U.keep.moves(ms, es, book, fs, world), U.Back{book, spec, fs, lock}, pl, world)
    == U.plan.up(U.up.moves(ms, es, book, fs, world), U.Back{book, spec, fs, lock}) : P.Plan}

def ran_up_same(pl, ms, es, book, spec, fs, lock, world, e):
  match world:
    case W.World{+args, +ledger, +listing, +replies, +ups}:
      +w : W.World = W.World{args, ledger, listing, replies, ups}
      +w2 = U.up.world(U.up.moves(ms, es, book, fs, w))
      +eds = Mv.edits(Mv.swaps(ms), Mv.after(es, U.files.of(w)))
      +back : U.Back = U.Back{book, spec, fs, lock}
      %Equal.sym(P.Plan, pl, P.plan(w2), e)
        : {U.ran.up(back, _, eds, w2) == U.plan.up(U.Up{w2, eds}, back) : P.Plan}
      %plan_refuses(w2)
        : {U.left.why(back, w2,
            U.edits.put(R.refuses(P.plan(w2)), eds, U.plan.back(P.plan(w2), U.writes(back, P.ledger.next(w2)))))
          == U.left.why(back, w2, U.edits.put(_, eds, U.plan.back(P.plan(w2), U.writes(back, P.ledger.next(w2)))))
          : P.Plan}
      {==}

# LAW: and so is the one run from what is kept with the dependencies' moves
law ran_up_with:
  for +pl: P.Plan
  for +es: List<&2, Led.Swap>
  for +book: Book.Book
  for +spec: WS.Spec
  for +fs: List<&2, J.Found>
  for +lock: String
  for +world: W.World
  for +e: {pl == P.plan(U.up.world(U.up.with(es, book, fs, lock, world))) : P.Plan}
  {U.ran.kept(U.keep(es, book, fs, lock, world), U.Back{book, spec, fs, lock}, pl, world)
    == U.plan.up(U.up.with(es, book, fs, lock, world), U.Back{book, spec, fs, lock}) : P.Plan}

def ran_up_with(pl, es, book, spec, fs, lock, world, e):
  +ms = U.cascaded(es, book, fs, lock, world)
  %Equal.sym(U.Kept, U.keep(es, book, fs, lock, world), U.keep.moves(ms, es, book, fs, world),
    Laws.kept_is_cascade(es, book, fs, lock, world))
    : {U.ran.kept(_, U.Back{book, spec, fs, lock}, pl, world)
      == U.plan.up(U.up.with(es, book, fs, lock, world), U.Back{book, spec, fs, lock}) : P.Plan}
  ran_up_same(pl, ms, es, book, spec, fs, lock, world, e)

# LAW: whatever a workspace root's upgrade step, the plan it runs from what
# was kept is the upgrade's
law kept_back_ran:
  for st: P.Step
  for +book: Book.Book
  for +spec: WS.Spec
  for +fs: List<&2, J.Found>
  for +lock: String
  for +only: String
  for +here: String
  for +ledger: Maybe<&2, Book.Book>
  for +listing: W.Listing
  for +replies: List<&2, W.Reply>
  for +ups: List<&2, Up.Reply>
  for +w2: W.World
  for +e: {Steps.ran.lock(st, U.Alone{}, w2, P.plan(w2)) == P.plan(w2) : P.Plan}
  for m: {w2 == U.up.world(U.up.of(book, fs, lock, W.World{W.Args{True{}, only, here}, ledger, listing, replies, ups}))
    : W.World}
  {Laws.ran.kept(st, U.Back{book, spec, fs, lock}, W.World{W.Args{True{}, only, here}, ledger, listing, replies, ups},
      U.plan(U.Back{book, spec, fs, lock}, W.World{W.Args{True{}, only, here}, ledger, listing, replies, ups}))
    == U.plan(U.Back{book, spec, fs, lock}, W.World{W.Args{True{}, only, here}, ledger, listing, replies, ups})
    : P.Plan}

def kept_back_ran(st, book, spec, fs, lock, only, here, ledger, listing, replies, ups, w2, e, m):
  match st:
    case P.Asking{_asks, _ups, _names}:
      {==}
    case P.Run{+pl}:
      +w : W.World = W.World{W.Args{True{}, only, here}, ledger, listing, replies, ups}
      +es = U.felt(U.moves.up(w), U.keep([], book, fs, lock, w))
      ran_up_with(pl, es, book, spec, fs, lock, w,
        Equal.trans(P.Plan, pl, P.plan(w2), P.plan(U.up.world(U.up.with(es, book, fs, lock, w))), e,
          Equal.cong(W.World, P.Plan, x => P.plan(x), w2, U.up.world(U.up.with(es, book, fs, lock, w)), m)))

# LAW: with nothing kept, the plan run is the one `ez lock` runs
law unkept_ran:
  for st: P.Step
  for +back: U.Back
  for +world: W.World
  for +other: P.Plan
  for k: {U.kept(back, world) == U.Unkept{} : U.Kept}
  for b: {Steps.ran.lock(st, back, world, other) == other : P.Plan}
  {Laws.ran.kept(st, back, world, other) == other : P.Plan}

def unkept_ran(st, back, world, other, k, b):
  match st:
    case P.Asking{_asks, _ups, _names}:
      {==}
    case P.Run{+pl}:
      %Equal.sym(U.Kept, U.kept(back, world), U.Unkept{}, k)
        : {U.ran.kept(_, back, pl, world) == other : P.Plan}
      b

def Laws.kept_runs_plan(back, world):
  match back:
    case U.Alone{}:
      unkept_ran(U.step(U.Alone{}, world), U.Alone{}, world, U.plan(U.Alone{}, world), {==},
        Steps.lock_step_runs_plan(U.Alone{}, world))
    case U.Back{+book, +spec, +fs, +lock}:
      match world:
        case W.World{+args, +ledger, +listing, +replies, +ups}:
          match args:
            case W.Args{up, +only, +here}:
              match up:
                case False{}:
                  +w : W.World = W.World{W.Args{False{}, only, here}, ledger, listing, replies, ups}
                  +back : U.Back = U.Back{book, spec, fs, lock}
                  unkept_ran(U.step(back, w), back, w, U.plan(back, w), {==}, Steps.lock_step_runs_plan(back, w))
                case True{}:
                  +w : W.World = W.World{W.Args{True{}, only, here}, ledger, listing, replies, ups}
                  +w2 = U.up.world(U.up.of(book, fs, lock, w))
                  kept_back_ran(U.step(U.Alone{}, w2), book, spec, fs, lock, only, here, ledger, listing, replies, ups,
                    w2, Steps.lock_step_runs_plan(U.Alone{}, w2), {==})

# LAW: with the same plan run and the same World read, the note is the same
law note_same:
  for +kp: U.Kept
  for from: Al.From
  for +held: Maybe<&2, H.Held>
  for +back: U.Back
  for +world: W.World
  for +pl: P.Plan
  for e: {U.ran.kept(kp, back, pl, world) == U.ran(back, pl, world) : P.Plan}
  for f: {U.plans.kept(kp, back, world) == U.plans.on(back, world) : W.World}
  {Said.ended.kept(kp, from, held, back, world, pl) == Said.ended(from, held, back, world, pl) : P.Plan}

def note_same(kp, from, held, back, world, pl, e, f):
  match from:
    case Al.Plain{}:
      %Equal.sym(P.Plan, U.ran.kept(kp, back, pl, world), U.ran(back, pl, world), e)
        : {V.with(_, Said.lock.kept(kp, held, back, world, _)) == Said.locked(held, back, world, pl) : P.Plan}
      %Equal.sym(W.World, U.plans.kept(kp, back, world), U.plans.on(back, world), f)
        : {V.with(U.ran(back, pl, world),
            V.noted(Said.held.text(held), P.lockfile(), _, U.ran(back, pl, world)))
          == Said.locked(held, back, world, pl) : P.Plan}
      {==}
    case Al.Upgraded{_uback, _uworld}:
      {==}

# LAW: whatever the step, the note from what was kept is the note
law kept_back_note:
  for st: P.Step
  for +from: Al.From
  for +held: Maybe<&2, H.Held>
  for +back: U.Back
  for +world: W.World
  for +other: P.Plan
  for a: {Laws.ran.kept(st, back, world, U.plan(back, world)) == U.plan(back, world) : P.Plan}
  for b: {Steps.ran.lock(st, back, world, U.plan(back, world)) == U.plan(back, world) : P.Plan}
  {Laws.noted.kept(st, from, held, back, world, other) == Laws.noted(st, from, held, back, world, other) : P.Plan}

def kept_back_note(st, from, held, back, world, other, a, b):
  match st:
    case P.Asking{_asks, _ups, _names}:
      {==}
    case P.Run{+pl}:
      note_same(U.kept(back, world), from, held, back, world, pl,
        Equal.trans(P.Plan, U.ran.kept(U.kept(back, world), back, pl, world), U.plan(back, world),
          U.ran(back, pl, world), a, Equal.sym(P.Plan, U.ran(back, pl, world), U.plan(back, world), b)),
        Laws.kept_plans_on(back, world))

def Laws.kept_note(from, held, back, world, other):
  kept_back_note(U.step(back, world), from, held, back, world, other, Laws.kept_runs_plan(back, world),
    Steps.lock_step_runs_plan(back, world))
