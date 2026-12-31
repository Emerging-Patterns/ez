# proofs of laws/MemberVersionMovesImports.bend
import Base
import ../src/check/eq.bend as Eq
import ../src/check/str.bend as Str
import ../src/ledger/upgrade.bend as U
import ../src/lock/lock.bend as L
import ../src/lock/book.bend as Book
import ../src/lock/plan.bend as LP
import ../src/lock/world.bend as LW
import ../src/pkg/pkg.bend as K
import ../src/ledger/manifest.bend as M
import ../src/ez/named.bend as Named
import ../src/add/moves.bend as Mvs
import ../src/ws/up.bend as UUp
import ../src/ws/moved.bend as Mv
import ./HashedMemberMovesCascade.bend as Cascade
import ../laws/HashedMemberMovesCascade.bend as Moves
import ../laws/MemberVersionMovesImports.bend as Laws

# a string that is not empty is not the empty one
def not_empty(to: String, ev: {String.is_empty(to) == False{} : Bool}) -> {String.eq(to, "") == False{} : Bool}:
  match to:
    case SNil{}:
      Eq.bit.absurd2(&2, {String.eq(SNil{}, "") == False{} : Bool}, ev)
    case SCon{_c, _cs}:
      {==}

def Laws.name_chosen(path, to, old, tl, now, base, only, dir, name, hash, found, named, other, chosen):
  +rest = Mv.moves(tl, now, base, only)
  %Equal.sym(Bool, String.is_empty(to), False{}, named)
    : {Mv.move.aim(_, to, Mv.at(now, path), Mv.hash.of(Mv.at(base, path)), old, only, rest)
      == Mv.Shift{name, old, to} <> rest : List<&2, Mv.Shift>}
  %Equal.sym(Maybe<&2, Mv.Held>, Mv.at(now, path), Some{Mv.Held{dir, name, hash}}, found)
    : {Mv.move.named(_, to, Mv.hash.of(Mv.at(base, path)), old, only, rest) == Mv.Shift{name, old, to} <> rest
      : List<&2, Mv.Shift>}
  Moves.move_chosen(dir, name, to,
    Bool.pick(String, String.eq(hash, Mv.hash.of(Mv.at(base, path))), to, ""), old, only, rest, other, chosen)

def Laws.name_rewritten(path, to, old, tl, now, base, only, dir, name, hash, found, named, other, unchosen, rewritten):
  +rest = Mv.moves(tl, now, base, only)
  %Equal.sym(Bool, String.is_empty(to), False{}, named)
    : {Mv.move.aim(_, to, Mv.at(now, path), Mv.hash.of(Mv.at(base, path)), old, only, rest)
      == Mv.Shift{name, old, to} <> rest : List<&2, Mv.Shift>}
  %Equal.sym(Maybe<&2, Mv.Held>, Mv.at(now, path), Some{Mv.Held{dir, name, hash}}, found)
    : {Mv.move.named(_, to, Mv.hash.of(Mv.at(base, path)), old, only, rest) == Mv.Shift{name, old, to} <> rest
      : List<&2, Mv.Shift>}
  %Equal.sym(Bool, String.eq(hash, Mv.hash.of(Mv.at(base, path))), False{}, rewritten)
    : {Mv.move.found(Some{Mv.Held{dir, name, to}}, Bool.pick(String, _, to, ""), old, only, rest)
      == Mv.Shift{name, old, to} <> rest : List<&2, Mv.Shift>}
  Moves.move_rewritten(dir, name, to, "", old, only, rest, other, unchosen, not_empty(to, named))

def Laws.name_left(path, to, old, tl, now, base, only, dir, name, hash, found, named, unchosen, same):
  +rest = Mv.moves(tl, now, base, only)
  %Equal.sym(Bool, String.is_empty(to), False{}, named)
    : {Mv.move.aim(_, to, Mv.at(now, path), Mv.hash.of(Mv.at(base, path)), old, only, rest) == rest
      : List<&2, Mv.Shift>}
  %Equal.sym(Maybe<&2, Mv.Held>, Mv.at(now, path), Some{Mv.Held{dir, name, hash}}, found)
    : {Mv.move.named(_, to, Mv.hash.of(Mv.at(base, path)), old, only, rest) == rest : List<&2, Mv.Shift>}
  %Equal.sym(Bool, String.eq(hash, Mv.hash.of(Mv.at(base, path))), True{}, same)
    : {Mv.move.found(Some{Mv.Held{dir, name, to}}, Bool.pick(String, _, to, ""), old, only, rest) == rest
      : List<&2, Mv.Shift>}
  Moves.move_untouched(dir, name, to, to, old, only, rest, unchosen, Eq.string_eq_self(to))

def Laws.nameless_as_before(_path, _old, _tl, _now, _base, _only):
  {==}

def Laws.lock_name_moves(nv, hash, tl, packs, rec, nvs, path, at, member, gone, renamed):
  +rest = Mv.named.locked(tl, packs, rec, nvs)
  +same = Mv.same.part(path, nvs, nv)
  %Equal.sym(String, Mv.path.of(Mv.by.hash(packs, hash)), path, at)
    : {Mv.named.put(Bool.or(Bool.or(String.is_empty(_), Mv.among(rec, nv)), Mv.same.part(_, nvs, nv)), nv, _, nvs, rest)
      == Mv.Held{path, Mv.hash.of(Mv.at(nvs, path)), nv} <> rest : List<&2, Mv.Held>}
  %Equal.sym(Bool, String.is_empty(path), False{}, member)
    : {Mv.named.put(Bool.or(Bool.or(_, Mv.among(rec, nv)), same), nv, path, nvs, rest)
      == Mv.Held{path, Mv.hash.of(Mv.at(nvs, path)), nv} <> rest : List<&2, Mv.Held>}
  %Equal.sym(Bool, Mv.among(rec, nv), False{}, gone)
    : {Mv.named.put(Bool.or(_, same), nv, path, nvs, rest)
      == Mv.Held{path, Mv.hash.of(Mv.at(nvs, path)), nv} <> rest : List<&2, Mv.Held>}
  %Equal.sym(Bool, same, False{}, renamed)
    : {Mv.named.put(_, nv, path, nvs, rest)
      == Mv.Held{path, Mv.hash.of(Mv.at(nvs, path)), nv} <> rest : List<&2, Mv.Held>}
  {==}

# whatever one side of an `or` is, it holds when the other does
law or_holds:
  for bb: Bool
  {Bool.or(bb, True{}) == True{} : Bool}

def or_holds(bb):
  match bb:
    case True{}:
      {==}
    case False{}:
      {==}

def Laws.recorded_name_stays(nv, hash, tl, packs, rec, nvs, still):
  +path = Mv.path.of(Mv.by.hash(packs, hash))
  +rest = Mv.named.locked(tl, packs, rec, nvs)
  +same = Mv.same.part(path, nvs, nv)
  %Equal.sym(Bool, Mv.among(rec, nv), True{}, still)
    : {Mv.named.put(Bool.or(Bool.or(String.is_empty(path), _), same), nv, path, nvs, rest) == rest : List<&2, Mv.Held>}
  %Equal.sym(Bool, Bool.or(String.is_empty(path), True{}), True{}, or_holds(String.is_empty(path)))
    : {Mv.named.put(Bool.or(_, same), nv, path, nvs, rest) == rest : List<&2, Mv.Held>}
  {==}

def Laws.present_name_left_to_lines(nv, hash, tl, packs, rec, nvs, same):
  +path = Mv.path.of(Mv.by.hash(packs, hash))
  +rest = Mv.named.locked(tl, packs, rec, nvs)
  +gone = Bool.or(String.is_empty(path), Mv.among(rec, nv))
  %Equal.sym(Bool, Mv.same.part(path, nvs, nv), True{}, same)
    : {Mv.named.put(Bool.or(gone, _), nv, path, nvs, rest) == rest : List<&2, Mv.Held>}
  %Equal.sym(Bool, Bool.or(gone, True{}), True{}, or_holds(gone))
    : {Mv.named.put(_, nv, path, nvs, rest) == rest : List<&2, Mv.Held>}
  {==}

def Laws.publisher_found(path, name, nv, tl, part, hit):
  %Equal.sym(Bool, String.eq(Named.hub.part(nv), part), True{}, hit)
    : {Mv.publisher.pick(_, Mv.Held{path, name, nv}, Mv.publisher(tl, part)) == Some{Mv.Held{path, name, nv}}
      : Maybe<&2, Mv.Held>}
  {==}

def Laws.publisher_later(path, name, nv, tl, part, miss):
  %Equal.sym(Bool, String.eq(Named.hub.part(nv), part), False{}, miss)
    : {Mv.publisher.pick(_, Mv.Held{path, name, nv}, Mv.publisher(tl, part)) == Mv.publisher(tl, part)
      : Maybe<&2, Mv.Held>}
  {==}

def Laws.stray_moves(nv, tl, seen, nvs, dir, name, to, new, found):
  %Equal.sym(Bool, Mv.among(seen, nv), False{}, new)
    : {Mv.stray.put(_, nv, Mv.publisher(nvs, Named.hub.part(nv)), Mv.strays(tl, Mv.judged(_, nv, seen), nvs))
      == Mv.Held{dir, to, nv} <> Mv.strays(tl, nv <> seen, nvs) : List<&2, Mv.Held>}
  %Equal.sym(Maybe<&2, Mv.Held>, Mv.publisher(nvs, Named.hub.part(nv)), Some{Mv.Held{dir, name, to}}, found)
    : {Mv.stray.put(False{}, nv, _, Mv.strays(tl, nv <> seen, nvs))
      == Mv.Held{dir, to, nv} <> Mv.strays(tl, nv <> seen, nvs) : List<&2, Mv.Held>}
  {==}

def Laws.outside_name_stays(nv, tl, seen, nvs, new, none):
  %Equal.sym(Bool, Mv.among(seen, nv), False{}, new)
    : {Mv.stray.put(_, nv, Mv.publisher(nvs, Named.hub.part(nv)), Mv.strays(tl, Mv.judged(_, nv, seen), nvs))
      == Mv.strays(tl, nv <> seen, nvs) : List<&2, Mv.Held>}
  %Equal.sym(Maybe<&2, Mv.Held>, Mv.publisher(nvs, Named.hub.part(nv)), None{}, none)
    : {Mv.stray.put(False{}, nv, _, Mv.strays(tl, nv <> seen, nvs)) == Mv.strays(tl, nv <> seen, nvs)
      : List<&2, Mv.Held>}
  {==}

def Laws.judged_name_passed(nv, tl, seen, nvs, known):
  %Equal.sym(Bool, Mv.among(seen, nv), True{}, known)
    : {Mv.stray.put(_, nv, Mv.publisher(nvs, Named.hub.part(nv)), Mv.strays(tl, Mv.judged(_, nv, seen), nvs))
      == Mv.strays(tl, seen, nvs) : List<&2, Mv.Held>}
  {==}

def Laws.names_of_all(_lock, _ds, _files):
  {==}

def Laws.written_read(_hd, _more, _files):
  {==}

def Laws.nameless_reads_nothing(_files):
  {==}

# a file under `.ez/` is not among the project's own
law laid_not_own:
  for +at: String
  for +text: String
  for +tl: List<&2, K.Source>
  for +under: {String.starts_with(at, ".ez/") == True{} : Bool}
  {Mv.own(K.Source{at, text} <> tl) == Mv.own(tl) : List<&2, K.Source>}

def laid_not_own(at, text, tl, under):
  %Equal.sym(Bool, String.starts_with(at, ".ez/"), True{}, under)
    : {Mv.own.put(_, K.Source{at, text}, Mv.own(tl)) == Mv.own(tl) : List<&2, K.Source>}
  {==}

# so no name is read from it
law laid_not_written_of:
  for +nvs: List<&2, Mv.Held>
  for +at: String
  for +text: String
  for +tl: List<&2, K.Source>
  for +under: {String.starts_with(at, ".ez/") == True{} : Bool}
  {Mv.written(nvs, K.Source{at, text} <> tl) == Mv.written(nvs, tl) : List<&2, String>}

def laid_not_written_of(nvs, at, text, tl, under):
  match nvs:
    case []:
      {==}
    case _hd <> _more:
      %Equal.sym(List<&2, K.Source>, Mv.own(K.Source{at, text} <> tl), Mv.own(tl), laid_not_own(at, text, tl, under))
        : {L.kids.named(Mv.texts.files(_)) == L.kids.named(Mv.texts.files(Mv.own(tl))) : List<&2, String>}
      {==}

def Laws.laid_stops_no_lock(lock, ledger, at, text, tl, under):
  +ds = Mv.deps.ledger(ledger)
  +now = Mv.now.ledger(ledger)
  +nvs = Mv.nvs(ds)
  +known = Mv.names.old(lock, ds)
  +seen = List.append(&2, String, Mv.spelled(known), Mv.recorded(ds))
  %Equal.sym(List<&2, K.Source>, Mv.own(K.Source{at, text} <> tl), Mv.own(tl), laid_not_own(at, text, tl, under))
    : {Mv.stale(Mv.moved(lock, ledger, K.Source{at, text} <> tl), _) == Mv.stale.in(lock, ledger, tl) : String}
  %Equal.sym(List<&2, String>, Mv.written(nvs, K.Source{at, text} <> tl), Mv.written(nvs, tl),
    laid_not_written_of(nvs, at, text, tl, under))
    : {Mv.stale(Mv.moves(List.append(&2, Mv.Held, Mv.locked(lock),
        List.append(&2, Mv.Held, known, Mv.strays(_, seen, nvs))), now, now, ""), Mv.own(tl))
      == Mv.stale.in(lock, ledger, tl) : String}
  {==}

def Laws.laid_moves_nothing(lock, ledger, at, text, tl, under):
  +ds = Mv.deps.ledger(ledger)
  +nvs = Mv.nvs(ds)
  +known = Mv.names.old(lock, ds)
  +seen = List.append(&2, String, Mv.spelled(known), Mv.recorded(ds))
  +hs = Mv.aim(List.append(&2, Mv.Held, Mv.locked(lock), Mv.now.ledger(ledger)), nvs)
  %Equal.sym(List<&2, K.Source>, Mv.own(K.Source{at, text} <> tl), Mv.own(tl), laid_not_own(at, text, tl, under))
    : {List.append(&2, Mv.Held, Mv.used(Mv.imported(Mv.idle.swaps(hs), _), hs),
        Mv.names.all(lock, ds, K.Source{at, text} <> tl))
      == Mv.old.of(lock, ledger, tl) : List<&2, Mv.Held>}
  %Equal.sym(List<&2, String>, Mv.written(nvs, K.Source{at, text} <> tl), Mv.written(nvs, tl),
    laid_not_written_of(nvs, at, text, tl, under))
    : {List.append(&2, Mv.Held, Mv.used(Mv.imported(Mv.idle.swaps(hs), Mv.own(tl)), hs),
        List.append(&2, Mv.Held, known, Mv.strays(_, seen, nvs)))
      == Mv.old.of(lock, ledger, tl) : List<&2, Mv.Held>}
  {==}

def Laws.laid_left(ss, at, text, tl, under):
  %Equal.sym(Bool, String.starts_with(at, ".ez/"), True{}, under)
    : {K.Source{at, Mvs.next.at(_, ss, text)} <> Mv.rewrite(ss, tl) == K.Source{at, text} <> Mv.rewrite(ss, tl)
      : List<&2, K.Source>}
  {==}

def Laws.laid_not_written(ss, at, text, tl, under):
  %Equal.sym(Bool, String.starts_with(at, ".ez/"), True{}, under)
    : {Mv.edit.put(Bool.not(String.eq(Mvs.next.at(_, ss, text), text)), at, Mvs.next.at(_, ss, text), Mv.edits(ss, tl))
      == Mv.edits(ss, tl) : List<&2, LP.Effect>}
  %Equal.sym(Bool, String.eq(text, text), True{}, Eq.string_eq_self(text))
    : {Mv.edit.put(Bool.not(_), at, text, Mv.edits(ss, tl)) == Mv.edits(ss, tl) : List<&2, LP.Effect>}
  {==}

def Laws.refusal_names_the_upgrade(_book, _spec, _fs, lock, world, es, why, stale):
  %Equal.sym(Bool, String.is_empty(Mv.stale.world(lock, world)), False{}, stale)
    : {LP.Plan{es, LP.Refused{Bool.pick(String, _, why, Mv.stale.world(lock, world))}}
      == LP.Plan{es, LP.Refused{Mv.stale.world(lock, world)}} : LP.Plan}
  {==}

def Laws.refusal_stands(back, world, es, why, none):
  %Equal.sym(String, UUp.why.stale(back, world), "", none)
    : {LP.Plan{es, LP.Refused{UUp.why.or(_, why)}} == LP.Plan{es, LP.Refused{why}} : LP.Plan}
  {==}

def Laws.success_stands(_back, _world, _es):
  {==}

def Laws.upgrade_refusal_judged(_w2, _eds, _back):
  {==}

def Laws.hub_dep_recorded(_name, _hash, _entry, nv, tl):
  %Equal.sym(Bool, String.eq(nv, nv), True{}, Eq.string_eq_self(nv))
    : {Bool.or(_, Mv.among(Mv.recorded(tl), nv)) == True{} : Bool}
  {==}

def Laws.member_recorded(_name, _hash, _entry, _path, nv, tl):
  %Equal.sym(Bool, String.eq(nv, nv), True{}, Eq.string_eq_self(nv))
    : {Bool.or(_, Mv.among(Mv.recorded(tl), nv)) == True{} : Bool}
  {==}

def Laws.member_goes_by(_name, _hash, _entry, path, nv, tl, named):
  %Equal.sym(Bool, String.is_empty(nv), False{}, named)
    : {List.append(&2, Mv.Held, Bool.pick(List<&2, Mv.Held>, _, [], [Mv.Held{path, "", nv}]), Mv.nvs(tl))
      == Mv.Held{path, "", nv} <> Mv.nvs(tl) : List<&2, Mv.Held>}
  {==}

def Laws.hash_aimed(_path, _name, _hash, _tl, _nvs):
  {==}

def Laws.old_of_all(_lock, _ledger, _files):
  {==}

def Laws.imported_counts(_hs):
  {==}

def Laws.nameless_always_counts(_path, _hash, _tl):
  {==}

def Laws.import_found(sw, more, _at, text, tl, line):
  Moves.line_rewritten(sw <> more, text, Mv.texts.files(tl), line)

def Laws.import_found_later(sw, more, _at, text, tl, later):
  Moves.line_rewritten_later(sw <> more, text, Mv.texts.files(tl), later)

def Laws.plain_reads_names(_lock, _ledger, _files):
  {==}

def Laws.says_name(old, at):
  %Equal.sym(Bool, String.contains(old, "@"), True{}, at)
    : {Mv.stale.by.pick(_, old) == "as " ++ old : String}
  {==}

def Laws.says_hash(old, no):
  %Equal.sym(Bool, String.contains(old, "@"), False{}, no)
    : {Mv.stale.by.pick(_, old) == "by " ++ old ++ ", the hash the lock records for it" : String}
  {==}
