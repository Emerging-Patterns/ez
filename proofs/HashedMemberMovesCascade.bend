# proofs of laws/HashedMemberMovesCascade.bend
import Base
import ../src/check/str.bend as Str
import ../src/check/eq.bend as Eq
import ../src/lock/plan.bend as P
import ../src/ledger/upgrade.bend as U
import ../src/lock/world.bend as W
import ../src/ws/joint.bend as J
import ../src/ws/up.bend as UUp
import ../src/ws/moved.bend as Mv
import ../src/add/moves.bend as Mvs
import ../src/pkg/pkg.bend as K
import ./WorkspaceUpgradeKeptOnce.bend as Kp
import ../laws/HashedMemberMovesCascade.bend as Laws

# ---------------------------------------------------------------------------
# a member imported by its hash, once it moved

def Laws.stale_plain_refuses(text, spec, fs, lock, world, why, ev, ew, en):
  %Equal.sym(Bool, W.args.upgrade(world), False{}, ev)
    : {UUp.plan.at(_, UUp.Back{text, spec, fs, lock}, world) == P.Plan{[], P.Refused{why}} : P.Plan}
  %Equal.sym(String, Mv.stale.world(lock, world), why, ew)
    : {UUp.plan.plain(String.is_empty(_), _, world) == P.Plan{[], P.Refused{why}} : P.Plan}
  %Equal.sym(Bool, String.is_empty(why), False{}, en)
    : {UUp.plan.plain(_, why, world) == P.Plan{[], P.Refused{why}} : P.Plan}
  {==}

def Laws.stale_plain_asks_nothing(text, spec, fs, lock, world, why, ev, ew, en):
  %Equal.sym(Bool, W.args.upgrade(world), False{}, ev)
    : {UUp.step.plain(String.is_empty(UUp.stale.at(_, lock, world)), UUp.stale.at(_, lock, world),
        UUp.plans.on(UUp.Back{text, spec, fs, lock}, world))
      == P.Run{P.Plan{[], P.Refused{why}}} : P.Step}
  %Equal.sym(String, Mv.stale.world(lock, world), why, ew)
    : {UUp.step.plain(String.is_empty(_), _, UUp.plans.on(UUp.Back{text, spec, fs, lock}, world))
      == P.Run{P.Plan{[], P.Refused{why}}} : P.Step}
  %Equal.sym(Bool, String.is_empty(why), False{}, en)
    : {UUp.step.plain(_, why, UUp.plans.on(UUp.Back{text, spec, fs, lock}, world))
      == P.Run{P.Plan{[], P.Refused{why}}} : P.Step}
  {==}

def Laws.stale_names_upgrade(name, old, new, rest, at, text, eh):
  %Equal.sym(Bool, String.eq(U.reimport.many([U.Swap{old, new}], text), text), False{}, eh)
    : {Bool.pick(String, _, Mv.stale.moves(rest, at, text),
        "ez: " ++ at ++ " imports workspace member " ++ name ++ " " ++ Mv.stale.by(old) ++
          ", and the member is " ++ new ++ " now; ez lock --upgrade --package " ++ name ++ " rewrites the import")
      == "ez: " ++ at ++ " imports workspace member " ++ name ++ " " ++ Mv.stale.by(old) ++
        ", and the member is " ++ new ++ " now; ez lock --upgrade --package " ++ name ++ " rewrites the import" : String}
  {==}

def Laws.stale_skips_move(name, old, new, rest, at, text, eh):
  %Equal.sym(Bool, String.eq(U.reimport.many([U.Swap{old, new}], text), text), True{}, eh)
    : {Bool.pick(String, _, Mv.stale.moves(rest, at, text),
        "ez: " ++ at ++ " imports workspace member " ++ name ++ " " ++ Mv.stale.by(old) ++
          ", and the member is " ++ new ++ " now; ez lock --upgrade --package " ++ name ++ " rewrites the import")
      == Mv.stale.moves(rest, at, text) : String}
  {==}

def Laws.stale_first_file(ms, at, text, tl, why, eh, en):
  %Equal.sym(String, Mv.stale.moves(ms, at, text), why, eh)
    : {Bool.pick(String, String.is_empty(_), Mv.stale(ms, tl), _) == why : String}
  %Equal.sym(Bool, String.is_empty(why), False{}, en)
    : {Bool.pick(String, _, Mv.stale(ms, tl), why) == why : String}
  {==}

def Laws.stale_skips_file(ms, at, text, tl, eh):
  %Equal.sym(String, Mv.stale.moves(ms, at, text), "", eh)
    : {Bool.pick(String, String.is_empty(_), Mv.stale(ms, tl), _) == Mv.stale(ms, tl) : String}
  {==}

def Laws.move_chosen(_path, name, new, base, old, only, rest, eo, ec):
  %Equal.sym(Bool, String.eq(new, old), False{}, eo)
    : {Mv.move.put(Bool.and(Bool.not(_), Bool.or(U.chosen(only, name), Bool.not(String.eq(new, base)))),
        name, old, new, rest) == Mv.Shift{name, old, new} <> rest : List<&2, Mv.Shift>}
  %Equal.sym(Bool, U.chosen(only, name), True{}, ec)
    : {Mv.move.put(Bool.or(_, Bool.not(String.eq(new, base))), name, old, new, rest)
      == Mv.Shift{name, old, new} <> rest : List<&2, Mv.Shift>}
  {==}

def Laws.move_rewritten(_path, name, new, base, old, only, rest, eo, ec, eb):
  %Equal.sym(Bool, String.eq(new, old), False{}, eo)
    : {Mv.move.put(Bool.and(Bool.not(_), Bool.or(U.chosen(only, name), Bool.not(String.eq(new, base)))),
        name, old, new, rest) == Mv.Shift{name, old, new} <> rest : List<&2, Mv.Shift>}
  %Equal.sym(Bool, U.chosen(only, name), False{}, ec)
    : {Mv.move.put(Bool.or(_, Bool.not(String.eq(new, base))), name, old, new, rest)
      == Mv.Shift{name, old, new} <> rest : List<&2, Mv.Shift>}
  %Equal.sym(Bool, String.eq(new, base), False{}, eb)
    : {Mv.move.put(Bool.not(_), name, old, new, rest) == Mv.Shift{name, old, new} <> rest : List<&2, Mv.Shift>}
  {==}

def Laws.move_same(_path, name, new, base, old, only, rest, eo):
  %Equal.sym(Bool, String.eq(new, old), True{}, eo)
    : {Mv.move.put(Bool.and(Bool.not(_), Bool.or(U.chosen(only, name), Bool.not(String.eq(new, base)))),
        name, old, new, rest) == rest : List<&2, Mv.Shift>}
  {==}

def Laws.move_untouched(_path, name, new, base, old, only, rest, ec, eb):
  %Equal.sym(Bool, U.chosen(only, name), False{}, ec)
    : {Mv.move.put(Bool.and(Bool.not(String.eq(new, old)), Bool.or(_, Bool.not(String.eq(new, base)))),
        name, old, new, rest) == rest : List<&2, Mv.Shift>}
  %Equal.sym(Bool, String.eq(new, base), True{}, eb)
    : {Mv.move.put(Bool.and(Bool.not(String.eq(new, old)), Bool.not(_)), name, old, new, rest) == rest
      : List<&2, Mv.Shift>}
  %Equal.sym(Bool, Bool.and(Bool.not(String.eq(new, old)), False{}), False{},
    Str.and_false(Bool.not(String.eq(new, old))))
    : {Mv.move.put(_, name, old, new, rest) == rest : List<&2, Mv.Shift>}
  {==}

def Laws.rewrite_reimports(ss, at, text, tl, project):
  %Equal.sym(Bool, String.starts_with(at, ".ez/"), False{}, project)
    : {K.Source{at, Mvs.next.at(_, ss, text)} <> Mv.rewrite(ss, tl)
      == K.Source{at, U.reimport.many(ss, text)} <> Mv.rewrite(ss, tl) : List<&2, K.Source>}
  {==}

def Laws.round_walks_again(_text, _fs, _files, _old, _base, _only, _ms):
  {==}

def Laws.cascade_stops(fuel, ctx, ms, es):
  %Equal.sym(Bool, Mv.moves.eq(ms, Mv.round(ctx, ms)), True{}, es)
    : {Mv.cascade.pick(_, ms, _u => Mv.cascade.go(fuel, ctx, Mv.round(ctx, ms))) == ms : List<&2, Mv.Shift>}
  {==}

def Laws.cascade_goes_on(fuel, ctx, ms, es):
  %Equal.sym(Bool, Mv.moves.eq(ms, Mv.round(ctx, ms)), False{}, es)
    : {Mv.cascade.pick(_, ms, _u => Mv.cascade.go(fuel, ctx, Mv.round(ctx, ms)))
      == Mv.cascade.go(fuel, ctx, Mv.round(ctx, ms)) : List<&2, Mv.Shift>}
  {==}

def Laws.after_rewrites(_es, _more, _at, _text, _tl):
  {==}

def Laws.after_still(_fs):
  {==}

def Laws.cascade_from_moved(es, book, fs, lock, world):
  Kp.cascaded_from(es, book, fs, lock, world)

def Laws.line_rewritten(es, text, tl, e):
  %Equal.sym(Bool, String.eq(U.reimport.many(es, text), text), False{}, e)
    : {Bool.or(Bool.not(_), Mv.rewrites(es, tl)) == True{} : Bool}
  {==}

# LAW: whatever one side of an `or` is, it holds when the other does
law or_holds:
  for bb: Bool
  {Bool.or(bb, True{}) == True{} : Bool}

def or_holds(bb):
  match bb:
    case True{}:
      {==}
    case False{}:
      {==}

def Laws.line_rewritten_later(es, text, tl, e):
  %Equal.sym(Bool, Mv.rewrites(es, tl), True{}, e)
    : {Bool.or(Bool.not(String.eq(U.reimport.many(es, text), text)), _) == True{} : Bool}
  or_holds(Bool.not(String.eq(U.reimport.many(es, text), text)))

def Laws.texts_of_members(_ask, _how, _manifest, _srcs, _tl):
  {==}

def Laws.felt_members(es, _jj, _files, seeds, eds, e):
  %Equal.sym(Bool, Mv.rewrites(es, Mv.texts(seeds)), True{}, e)
    : {UUp.felt.at(Bool.or(Bool.not(List.is_empty(&2, P.Effect, eds)), _), es) == es : List<&2, U.Swap>}
  %Equal.sym(Bool, Bool.or(Bool.not(List.is_empty(&2, P.Effect, eds)), True{}), True{},
    or_holds(Bool.not(List.is_empty(&2, P.Effect, eds))))
    : {UUp.felt.at(_, es) == es : List<&2, U.Swap>}
  {==}

def Laws.felt_standing(_es, _jj, _files, _seeds, _ed, _eds):
  {==}

def Laws.up_plans_moved(book, _spec, fs, lock, world, es, ev, ef):
  %Equal.sym(Bool, W.args.upgrade(world), True{}, ev)
    : {UUp.world.at(_, book, fs, lock, world)
      == Mv.world.moved(
        J.joint(book, fs, Mv.rewrite(Mv.swaps(UUp.cascaded(es, book, fs, lock, world)),
          Mv.after(es, UUp.files.of(world)))),
        fs,
        Mv.rewrite(Mv.swaps(UUp.cascaded(es, book, fs, lock, world)), UUp.files.of(world)),
        Mv.rewrite(Mv.swaps(UUp.cascaded(es, book, fs, lock, world)), Mv.after(es, UUp.files.of(world))),
        world) : W.World}
  %Equal.sym(List<&2, U.Swap>, UUp.felt(UUp.moves.up(world), UUp.keep([], book, fs, lock, world)), es, ef)
    : {UUp.up.world(UUp.up.with(_, book, fs, lock, world))
      == Mv.world.moved(
        J.joint(book, fs, Mv.rewrite(Mv.swaps(UUp.cascaded(es, book, fs, lock, world)),
          Mv.after(es, UUp.files.of(world)))),
        fs,
        Mv.rewrite(Mv.swaps(UUp.cascaded(es, book, fs, lock, world)), UUp.files.of(world)),
        Mv.rewrite(Mv.swaps(UUp.cascaded(es, book, fs, lock, world)), Mv.after(es, UUp.files.of(world))),
        world) : W.World}
  {==}

# LAW: a write that is not the lock's keeps its place ahead of the writes put
# before the lock's
law other_write:
  for hit: Bool
  for +eds: List<&2, P.Effect>
  for +hd: P.Effect
  for +tl: List<&2, P.Effect>
  for +rest: List<&2, P.Effect>
  for +out: List<&2, P.Effect>
  for e: {hit == False{} : Bool}
  for ih: {rest == out : List<&2, P.Effect>}
  {UUp.lock.at(hit, eds, hd, tl, rest) == hd <> out : List<&2, P.Effect>}

def other_write(hit, eds, hd, tl, rest, out, e, ih):
  match hit:
    case False{}:
      Equal.cong(List<&2, P.Effect>, List<&2, P.Effect>, xs => hd <> xs, rest, out, ih)
    case True{}:
      Eq.bit.absurd2(&2, {UUp.lock.at(True{}, eds, hd, tl, rest) == hd <> out : List<&2, P.Effect>}, e)

def Laws.members_written_last(eds, front, text, e):
  match front:
    case []:
      {==}
    case P.Write{+at, +body} <> +tl:
      other_write(String.eq(at, P.lockfile()), eds, P.Write{at, body},
        List.append(&2, P.Effect, tl, [P.Write{P.lockfile(), text}]),
        UUp.edits.before(eds, List.append(&2, P.Effect, tl, [P.Write{P.lockfile(), text}])),
        List.append(&2, P.Effect, tl, List.append(&2, P.Effect, eds, [P.Write{P.lockfile(), text}])),
        Eq.not.true(String.eq(at, P.lockfile()),
          Eq.and.left(Bool.not(String.eq(at, P.lockfile())), Laws.unlocked(tl), e)),
        Laws.members_written_last(eds, tl, text,
          Eq.and.right(Bool.not(String.eq(at, P.lockfile())), Laws.unlocked(tl), e)))
    case P.Lay{pl, hash, files} <> +tl:
      Equal.cong(List<&2, P.Effect>, List<&2, P.Effect>, xs => P.Lay{pl, hash, files} <> xs,
        UUp.edits.before(eds, List.append(&2, P.Effect, tl, [P.Write{P.lockfile(), text}])),
        List.append(&2, P.Effect, tl, List.append(&2, P.Effect, eds, [P.Write{P.lockfile(), text}])),
        Laws.members_written_last(eds, tl, text, e))
    case P.Drop{hash} <> +tl:
      Equal.cong(List<&2, P.Effect>, List<&2, P.Effect>, xs => P.Drop{hash} <> xs,
        UUp.edits.before(eds, List.append(&2, P.Effect, tl, [P.Write{P.lockfile(), text}])),
        List.append(&2, P.Effect, tl, List.append(&2, P.Effect, eds, [P.Write{P.lockfile(), text}])),
        Laws.members_written_last(eds, tl, text, e))
    case P.Say{say} <> +tl:
      Equal.cong(List<&2, P.Effect>, List<&2, P.Effect>, xs => P.Say{say} <> xs,
        UUp.edits.before(eds, List.append(&2, P.Effect, tl, [P.Write{P.lockfile(), text}])),
        List.append(&2, P.Effect, tl, List.append(&2, P.Effect, eds, [P.Write{P.lockfile(), text}])),
        Laws.members_written_last(eds, tl, text, e))
    case P.Name{nv, hash} <> +tl:
      Equal.cong(List<&2, P.Effect>, List<&2, P.Effect>, xs => P.Name{nv, hash} <> xs,
        UUp.edits.before(eds, List.append(&2, P.Effect, tl, [P.Write{P.lockfile(), text}])),
        List.append(&2, P.Effect, tl, List.append(&2, P.Effect, eds, [P.Write{P.lockfile(), text}])),
        Laws.members_written_last(eds, tl, text, e))

def Laws.edits_write_changed(ss, at, text, tl, project, ec, el):
  %Equal.sym(Bool, String.starts_with(at, ".ez/"), False{}, project)
    : {Mv.edit.put(Bool.not(String.eq(Mvs.next.at(_, ss, text), text)), at, Mvs.next.at(_, ss, text), Mv.edits(ss, tl))
      == P.Write{at, U.reimport.many(ss, text)} <> Mv.edits(ss, tl) : List<&2, P.Effect>}
  %Equal.sym(Bool, String.eq(U.reimport.many(ss, text), text), False{}, ec)
    : {Mv.edit.put(Bool.not(_), at, U.reimport.many(ss, text), Mv.edits(ss, tl))
      == P.Write{at, U.reimport.many(ss, text)} <> Mv.edits(ss, tl) : List<&2, P.Effect>}
  %Equal.sym(Bool, String.eq(at, P.lockfile()), False{}, el)
    : {Bool.pick(List<&2, P.Effect>, _, Mv.edits(ss, tl), P.Write{at, U.reimport.many(ss, text)} <> Mv.edits(ss, tl))
      == P.Write{at, U.reimport.many(ss, text)} <> Mv.edits(ss, tl) : List<&2, P.Effect>}
  {==}

def Laws.edits_skip_unchanged(ss, at, text, tl, project, ec):
  %Equal.sym(Bool, String.starts_with(at, ".ez/"), False{}, project)
    : {Mv.edit.put(Bool.not(String.eq(Mvs.next.at(_, ss, text), text)), at, Mvs.next.at(_, ss, text), Mv.edits(ss, tl))
      == Mv.edits(ss, tl) : List<&2, P.Effect>}
  %Equal.sym(Bool, String.eq(U.reimport.many(ss, text), text), True{}, ec)
    : {Mv.edit.put(Bool.not(_), at, U.reimport.many(ss, text), Mv.edits(ss, tl)) == Mv.edits(ss, tl)
      : List<&2, P.Effect>}
  {==}