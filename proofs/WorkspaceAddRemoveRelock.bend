# proofs of laws/WorkspaceAddRemoveRelock.bend
import Base
import ../src/check/eq.bend as Eq
import ../src/relock/relock.bend as R
import ../src/lock/plan.bend as P
import ../src/ledger/manifest.bend as M
import ../src/ledger/render.bend as Rend
import ../src/lock/world.bend as W
import ../src/lock/book.bend as Book
import ../src/lock/asks.bend as Asks
import ../src/add/plan.bend as AP
import ../src/add/world.bend as A
import ../src/add/relock.bend as AR
import ../src/remove/plan.bend as RP
import ../src/remove/relock.bend as RR
import ../src/ws/workspace.bend as WWorkspace
import ../src/ws/joint.bend as J
import ../src/ws/up.bend as UUp
import ../src/ws/spread.bend as Sp
import ../src/ws/relock.bend as Rel
import ../laws/WorkspaceAddRemoveRelock.bend as Laws
import ./lemmas/RoundsAskSomething.bend as M9
import ./lemmas/AddPlanEffects.bend as M1

# ---------------------------------------------------------------------------
# `ez add` and `ez remove` in a workspace

def Laws.at_write(_at, _path, _text):
  {==}

def Laws.at_committed(_at, _hash, _fs):
  {==}

def Laws.at_cache(_at, _hash, _fs):
  {==}

def Laws.at_drop(_at, _hash):
  {==}

def Laws.at_say(_at, _text):
  {==}

def Laws.at_name(_at, _nv, _hash):
  {==}

def Laws.at_plan_effects(_at, pl):
  match pl:
    case P.Plan{_es, _o}:
      {==}

def Laws.at_plan_refuses(_at, pl):
  match pl:
    case P.Plan{_es, o}:
      match o:
        case P.Success{}:
          {==}
        case P.Refused{_why}:
          {==}

def Laws.keep_root(old, text, spec, mm, ws, rd):
  %Equal.sym(WWorkspace.Read, WWorkspace.spec.of(old), WWorkspace.Root{spec}, ws)
    : {Rel.keep.read(_, old, text) == UUp.root.text(mm, spec, WWorkspace.root.of(old)) : String}
  %Equal.sym(M.Read, M.parse(text), M.Good{mm}, rd)
    : {Rel.keep.parsed(_, spec, WWorkspace.root.of(old), text) == UUp.root.text(mm, spec,
        WWorkspace.root.of(old)) : String}
  {==}

def Laws.keep_lone(old, text, ws):
  %Equal.sym(WWorkspace.Read, WWorkspace.spec.of(old), WWorkspace.Lone{}, ws) : {Rel.keep.read(_, old,
      text) == text : String}
  {==}

def Laws.keep_ledger_write(_old, _text):
  {==}

def Laws.keep_other_write(old, path, text, other):
  %Equal.sym(Bool, String.eq(path, "ez.toml"), False{}, other)
    : {Rel.keep.write(_, old, path, text) == P.Write{path, text} : P.Effect}
  {==}

def Laws.edit_root(_old, _es, _outcome):
  {==}

def Laws.edit_member(_hd, _tl, _old, _pl):
  {==}

def Laws.ledgers_root(_new, _text, _fs):
  {==}

def Laws.ledgers_member(_hd, _tl, _new, _text, _fs):
  {==}

def Laws.put_found_hit(path, was, tl, book):
  %Equal.sym(Bool, String.eq(path, path), True{}, Eq.string_eq_self(path))
    : {Rel.put.pick(_, path, was, book, Rel.put.found(tl, path, book))
      == J.Found{path, book} <> Rel.put.found(tl, path, book) : List<&2, J.Found>}
  {==}

def Laws.put_found_miss(fp, was, tl, path, book, other):
  %Equal.sym(Bool, String.eq(fp, path), False{}, other)
    : {Rel.put.pick(_, fp, was, book, Rel.put.found(tl, path, book))
      == J.Found{fp, was} <> Rel.put.found(tl, path, book) : List<&2, J.Found>}
  {==}

def Laws.ledgers_write(_at, rel, book, fs, _listing, _lock, pl, next, was, new, put):
  %Equal.sym(P.Wrote, P.put.plan(pl, "ez.toml"), P.Put{new}, put)
    : {Rel.ledgers.at(rel, Rel.new.of(R.ledger.of(_, next, was)), book, fs)
      == Rel.ledgers.at(rel, Asks.book(new, next), book, fs) : Rel.Ledgers}
  {==}

def Laws.lock_root_plain(at, _rel, _was, _found, listing, lock, book, fs, rs, spec, mm, ws, jj):
  %Equal.sym(WWorkspace.Read, WWorkspace.spec.of(Book.text(book)), WWorkspace.Root{spec}, ws)
    : {Rel.lock.plan(Rel.lock.read(_, at, book, fs, listing, lock, rs))
      == UUp.plan(UUp.Back{book, spec, fs, lock}, W.World{W.Args{False{}, "", at},
        Some{Book.alone(Rend.show(mm))}, listing,
        List.append(&2, W.Reply, J.seeds(J.Joint{mm}, J.tree(fs, J.files(listing))), rs), []}) : P.Plan}
  %Equal.sym(J.Joint, J.joint(book, fs, J.files(listing)), J.Joint{mm}, jj)
    : {Rel.lock.plan(Rel.lock.joint(_, at, book, spec, fs, listing, lock, rs))
      == UUp.plan(UUp.Back{book, spec, fs, lock}, W.World{W.Args{False{}, "", at},
        Some{Book.alone(Rend.show(mm))}, listing,
        List.append(&2, W.Reply, J.seeds(J.Joint{mm}, J.tree(fs, J.files(listing))), rs), []}) : P.Plan}
  {==}

def Laws.lock_root_clash(at, _rel, _was, _found, listing, lock, book, fs, rs, spec, why, ws, jj):
  %Equal.sym(WWorkspace.Read, WWorkspace.spec.of(Book.text(book)), WWorkspace.Root{spec}, ws)
    : {Rel.lock.plan(Rel.lock.read(_, at, book, fs, listing, lock, rs)) == P.Plan{[], P.Refused{why}} : P.Plan}
  %Equal.sym(J.Joint, J.joint(book, fs, J.files(listing)), J.Clash{why}, jj)
    : {Rel.lock.plan(Rel.lock.joint(_, at, book, spec, fs, listing, lock, rs)) == P.Plan{[], P.Refused{why}}
      : P.Plan}
  {==}

def Laws.lock_root_bad(at, _rel, _was, _found, listing, lock, book, fs, rs, why, ws):
  %Equal.sym(WWorkspace.Read, WWorkspace.spec.of(Book.text(book)), WWorkspace.Bad{why}, ws)
    : {Rel.lock.plan(Rel.lock.read(_, at, book, fs, listing, lock, rs)) == P.Plan{[], P.Refused{why}} : P.Plan}
  {==}

def Laws.add_ws_locks_what_it_writes(_root, _aw, _listing, _locks):
  {==}

def Laws.rooted_moved_files(_at, _rel, _text, _found, _listing, _lock, _ss):
  {==}

def Laws.add_ws_leaves_moved_ledgers(book, fs, ch, spec, ws):
  %Equal.sym(WWorkspace.Read, WWorkspace.spec.of(Book.text(book)), WWorkspace.Root{spec}, ws)
    : {Rel.spread.read(_, book, fs, ch) == Rel.Ledgers{Sp.root.book(spec, book, ch),
        Sp.founds(fs, Sp.dirs(spec, book, fs), ch)} : Rel.Ledgers}
  {==}

def Laws.add_ws_moves_by_pin(root, aw, _dep, rec):
  %rec : {Rel.add.ledgers(root, aw) == Rel.spread(Rel.add.own(root, aw), Sp.Change{
    Sp.gone(A.rename(aw), M.find(Rel.entries(Rel.rooted.ledgers(root)), M.dep.name(_)), _),
    Sp.Moving{Sp.olds(A.rename(aw), M.dep.name(_), Sp.several(M.source.dep(_),
      Rel.entries(Rel.rooted.ledgers(root))), Rel.entries(Rel.rooted.ledgers(root))), _}}) : Rel.Ledgers}
  {==}

def Laws.add_ws_reads_every_ledger(book, fs, spec, ws):
  %Equal.sym(WWorkspace.Read, WWorkspace.spec.of(Book.text(book)), WWorkspace.Root{spec}, ws)
    : {Rel.entries.read(_, book, fs) == List.append(&2, M.Dep, Sp.entries.read(Book.read(book), ""),
        Sp.entries.founds(fs, Sp.dirs(spec, book, fs))) : List<&2, M.Dep>}
  {==}

def Laws.add_ws_writes_moves(_root, _aw):
  {==}

def Laws.spread_writes_root(_ot, _os, _nt, _ns, _name):
  {==}

def Laws.no_swap_moves_no_member(_lg, _listing, _lock):
  {==}

def Laws.swaps_carry_members(_sw, _ss, _text, _fs, _listing, _lock):
  {==}

def Laws.add_ws_runs_add_then_lock(root, w, ok):
  match w:
    case AR.World{+a, +listing, +locks}:
      M1.join_effects(Rel.add.edit(root, a),
        Rel.at.plan(Rel.rooted.at(root), Rel.lock.plan(Rel.add.lock(root, AR.World{a, listing, locks}))),
        List.append(&2, P.Effect, Rel.add.moves(root, a),
          Rel.add.notes(Rel.add.lock(root, AR.World{a, listing, locks}), a)), AR.tail(), ok)

# LAW: the root's lock plan, from the root, refuses when the plan does
law at_plan_refused:
  for +at: String
  for pl: P.Plan
  for r: {R.refuses(pl) == True{} : Bool}
  {R.refuses(Rel.at.plan(at, pl)) == True{} : Bool}

def at_plan_refused(at, pl, r):
  match pl:
    case P.Plan{es, o}:
      match o:
        case P.Success{}:
          Eq.bit.absurd(&2, {R.refuses(Rel.at.plan(at, P.Plan{es, P.Success{}})) == True{} : Bool}, r)
        case P.Refused{_why}:
          {==}

def Laws.add_ws_refuses_with_lock(root, w, r):
  match w:
    case AR.World{+a, +listing, +locks}:
      +lk = Rel.lock.plan(Rel.add.lock(root, AR.World{a, listing, locks}))
      M1.join_refuses_lock(Rel.add.edit(root, a), Rel.at.plan(Rel.rooted.at(root), lk),
        List.append(&2, P.Effect, Rel.add.moves(root, a),
          Rel.add.notes(Rel.add.lock(root, AR.World{a, listing, locks}), a)), AR.tail(),
        at_plan_refused(Rel.rooted.at(root), lk, r))

def Laws.add_ws_notes(_back, _world, _aw):
  {==}

def Laws.add_own(_w):
  {==}

def Laws.add_own_next(_w):
  {==}

def Laws.add_inside(_root, _w):
  {==}

def Laws.remove_ws_locks_what_it_writes(_root, _rw, _here, _listing, _locks):
  {==}

# the effects of a plan `ez remove` makes that succeeds, with which files it
# reports given as `still`
law unless_effects:
  for still: List<&2, String>
  for +e: P.Plan
  for +l: P.Plan
  for ok: {R.refuses(Rel.remove.unless(still, R.join(e, l, [], RR.tail()))) == False{} : Bool}
  {P.effects(Rel.remove.unless(still, R.join(e, l, [], RR.tail())))
    == List.append(&2, P.Effect, P.effects(e), P.effects(l)) : List<&2, P.Effect>}

def unless_effects(still, e, l, ok):
  match still:
    case []:
      M1.join_effects(e, l, [], RR.tail(), ok)
    case hd <> tl:
      Eq.bit.absurd2(&2, {P.effects(Rel.remove.unless(hd <> tl, R.join(e, l, [], RR.tail())))
        == List.append(&2, P.Effect, P.effects(e), P.effects(l)) : List<&2, P.Effect>}, ok)

def Laws.remove_ws_runs_remove_then_lock(root, w, ok):
  match w:
    case RR.World{+r, +here, +listing, +locks}:
      unless_effects(Rel.remove.still(root, r), Rel.remove.edit(root, r),
        Rel.at.plan(Rel.rooted.at(root), Rel.lock.plan(Rel.remove.lock(root, RR.World{r, here, listing, locks}))), ok)

# a plan `ez remove` makes refuses when the one under it does
law unless_refused:
  for still: List<&2, String>
  for +pl: P.Plan
  for r: {R.refuses(pl) == True{} : Bool}
  {R.refuses(Rel.remove.unless(still, pl)) == True{} : Bool}

def unless_refused(still, pl, r):
  match still:
    case []:
      r
    case _hd <> _tl:
      {==}

def Laws.remove_ws_refuses_with_lock(root, w, rf):
  match w:
    case RR.World{+r, +here, +listing, +locks}:
      +lk = Rel.lock.plan(Rel.remove.lock(root, RR.World{r, here, listing, locks}))
      unless_refused(Rel.remove.still(root, r), Rel.remove.joined(root, RR.World{r, here, listing, locks}),
        M1.join_refuses_lock(Rel.remove.edit(root, r), Rel.at.plan(Rel.rooted.at(root), lk), [], RR.tail(),
          at_plan_refused(Rel.rooted.at(root), lk, rf)))

def Laws.remove_own(_w):
  {==}

def Laws.remove_own_next(_w):
  {==}

def Laws.remove_inside(_root, _w):
  {==}

# ---------------------------------------------------------------------------
# a round of questions for the root's lock is never empty

def Laws.add_ws_asks_something(root, w, _asks, round):
  %round : {M9.add.idle(_) == False{} : Bool}
  M9.add_ws_next(AP.next(AR.add(w)), root, w)

def Laws.remove_ws_asks_something(root, w, _asks, round):
  %round : {M9.remove.idle(_) == False{} : Bool}
  M9.remove_ws_made(Rel.remove.stops(Rel.Inside{root}, RR.remove(w)), root, w)
