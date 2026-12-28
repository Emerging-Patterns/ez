# proofs of laws/AddMovesImports.bend
import Base
import ../src/check/eq.bend as Eq
import ../src/check/str.bend as Str
import ../src/ledger/manifest.bend as M
import ../src/ledger/upgrade.bend as U
import ../src/lock/plan.bend as P
import ../src/lock/world.bend as W
import ../src/add/moves.bend as Mvs
import ../src/add/world.bend as A
import ../src/add/relock.bend as AR
import ../laws/UpgradeRewritesImports.bend as L1
import ../laws/RewriteKeepsOtherLines.bend as L2
import ../laws/defs/WorldAfterLock.bend as D2
import ../laws/AddMovesImports.bend as Laws
import ./RewriteKeepsOtherLines.bend as M1
import ./UpgradeRewritesImports.bend as M2

# LAW: what moves was named
law moved_full:
  for +old: String
  for +new: String
  for hit: {Mvs.moved(old, new) == True{} : Bool}
  {String.is_empty(old) == False{} : Bool}

def moved_full(old, new, hit):
  match old:
    case SNil{}:
      Eq.bit.absurd(&2, {String.is_empty("") == False{} : Bool}, hit)
    case SCon{_c, _t}:
      {==}

def Laws.moves_hub(_name, _entry, _next, oh, nh, on, nn, hash, named, full):
  %Equal.sym(Bool, String.is_empty(on), False{}, moved_full(on, nn, named))
    : {Mvs.put(Mvs.moved(oh, Bool.pick(String, _, Bool.pick(String, String.is_empty(nn), nh, nn), nh)), oh,
        Bool.pick(String, _, Bool.pick(String, String.is_empty(nn), nh, nn), nh),
        Mvs.put(Mvs.moved(on, Bool.pick(String, String.is_empty(nn), nh, nn)), on,
          Bool.pick(String, String.is_empty(nn), nh, nn), [])) == [U.Swap{oh, nh}, U.Swap{on, nn}] : List<&2, U.Swap>}
  %Equal.sym(Bool, String.is_empty(nn), False{}, full)
    : {Mvs.put(Mvs.moved(oh, nh), oh, nh, Mvs.put(Mvs.moved(on, Bool.pick(String, _, nh, nn)), on,
        Bool.pick(String, _, nh, nn), [])) == [U.Swap{oh, nh}, U.Swap{on, nn}] : List<&2, U.Swap>}
  %Equal.sym(Bool, Mvs.moved(oh, nh), True{}, hash)
    : {Mvs.put(_, oh, nh, Mvs.put(Mvs.moved(on, nn), on, nn, [])) == [U.Swap{oh, nh}, U.Swap{on, nn}]
      : List<&2, U.Swap>}
  %Equal.sym(Bool, Mvs.moved(on, nn), True{}, named)
    : {U.Swap{oh, nh} <> Mvs.put(_, on, nn, []) == [U.Swap{oh, nh}, U.Swap{on, nn}] : List<&2, U.Swap>}
  {==}

def Laws.moves_git(old, new, git, hash):
  match old:
    case M.Dep{+n, +h, +e, s}:
      match s:
        case M.Hub{+nv}:
          Eq.bit.absurd(&2, {Mvs.of(M.Dep{n, h, e, M.Hub{nv}}, new) == [U.Swap{h, Mvs.spelled(new)}]
            : List<&2, U.Swap>}, git)
        case M.Git{_url, _rev, _tag, _root, _nar, _vend}:
          %Equal.sym(Bool, Mvs.moved(h, Mvs.spelled(new)), True{}, hash)
            : {Mvs.put(_, h, Mvs.spelled(new), []) == [U.Swap{h, Mvs.spelled(new)}] : List<&2, U.Swap>}
          {==}
        case M.Member{+path, +nv}:
          Eq.bit.absurd(&2, {Mvs.of(M.Dep{n, h, e, M.Member{path, nv}}, new) == [U.Swap{h, Mvs.spelled(new)}]
            : List<&2, U.Swap>}, git)

# LAW: an import names a git package by its hash
law spelled_git:
  for +dep: M.Dep
  for git: {M.source.is_git(M.source.dep(dep)) == True{} : Bool}
  {Mvs.spelled(dep) == M.dep.hash(dep) : String}

def spelled_git(dep, git):
  match dep:
    case M.Dep{+n, +h, +e, s}:
      match s:
        case M.Hub{+nv}:
          Eq.bit.absurd(&2, {Mvs.spelled(M.Dep{n, h, e, M.Hub{nv}}) == h : String}, git)
        case M.Git{_url, _rev, _tag, _root, _nar, _vend}:
          {==}
        case M.Member{_path, _nv}:
          {==}

# LAW: a choice between two that are one is that one
law pick_same:
  for hit: Bool
  for +text: String
  {Bool.pick(String, hit, text, text) == text : String}

def pick_same(hit, _text):
  match hit:
    case True{}:
      {==}
    case False{}:
      {==}

def Laws.moves_hub_to_git(old, new, git, hash, named):
  +oh = M.dep.hash(old)
  +on = Mvs.named(M.source.dep(old))
  +nh = M.dep.hash(new)
  %Equal.sym(String, Mvs.spelled(new), nh, spelled_git(new, git))
    : {Mvs.put(Mvs.moved(oh, Bool.pick(String, String.is_empty(on), _, nh)), oh,
        Bool.pick(String, String.is_empty(on), _, nh), Mvs.put(Mvs.moved(on, _), on, _, []))
      == [U.Swap{oh, nh}, U.Swap{on, nh}] : List<&2, U.Swap>}
  %Equal.sym(String, Bool.pick(String, String.is_empty(on), nh, nh), nh, pick_same(String.is_empty(on), nh))
    : {Mvs.put(Mvs.moved(oh, _), oh, _, Mvs.put(Mvs.moved(on, nh), on, nh, []))
      == [U.Swap{oh, nh}, U.Swap{on, nh}] : List<&2, U.Swap>}
  %Equal.sym(Bool, Mvs.moved(oh, nh), True{}, hash)
    : {Mvs.put(_, oh, nh, Mvs.put(Mvs.moved(on, nh), on, nh, [])) == [U.Swap{oh, nh}, U.Swap{on, nh}]
      : List<&2, U.Swap>}
  %Equal.sym(Bool, Mvs.moved(on, nh), True{}, named)
    : {U.Swap{oh, nh} <> Mvs.put(_, on, nh, []) == [U.Swap{oh, nh}, U.Swap{on, nh}] : List<&2, U.Swap>}
  {==}

# LAW: what is named as it was does not move
law moved_self:
  for +name: String
  {Mvs.moved(name, name) == False{} : Bool}

def moved_self(name):
  %Equal.sym(Bool, String.eq(name, name), True{}, Eq.string_eq_self(name))
    : {Bool.and(Bool.not(String.is_empty(name)), Bool.not(_)) == False{} : Bool}
  Str.and_false(Bool.not(String.is_empty(name)))

# LAW: a hash and a name that are as they were make no move
law put_self:
  for +hash: String
  for +name: String
  {Mvs.put(Mvs.moved(hash, hash), hash, hash, Mvs.put(Mvs.moved(name, name), name, name, [])) == []
    : List<&2, U.Swap>}

def put_self(hash, name):
  %Equal.sym(Bool, Mvs.moved(hash, hash), False{}, moved_self(hash))
    : {Mvs.put(_, hash, hash, Mvs.put(Mvs.moved(name, name), name, name, [])) == [] : List<&2, U.Swap>}
  %Equal.sym(Bool, Mvs.moved(name, name), False{}, moved_self(name))
    : {Mvs.put(_, name, name, []) == [] : List<&2, U.Swap>}
  {==}

# LAW: a hash that is as it was, of a dependency with no name, makes no move
law put_unnamed:
  for +hash: String
  {Mvs.put(Mvs.moved(hash, hash), hash, hash, []) == [] : List<&2, U.Swap>}

def put_unnamed(hash):
  %Equal.sym(Bool, Mvs.moved(hash, hash), False{}, moved_self(hash))
    : {Mvs.put(_, hash, hash, []) == [] : List<&2, U.Swap>}
  {==}

def Laws.moves_same(dep):
  match dep:
    case M.Dep{_n, +h, _e, s}:
      match s:
        case M.Hub{nv}:
          match nv:
            case SNil{}:
              put_unnamed(h)
            case SCon{+c, +t}:
              put_self(h, SCon{c, t})
        case M.Git{_url, _rev, _tag, _root, _nar, _vend}:
          put_unnamed(h)
        case M.Member{_path, _nv}:
          put_unnamed(h)

def Laws.new_name_moves_nothing(aw, new):
  %Equal.sym(M.Dep, M.find(A.deps(aw), M.dep.name(AR.dep(aw))), M.Dep{"", "", "", M.Hub{""}}, new)
    : {Mvs.of(_, AR.dep(aw)) == [] : List<&2, U.Swap>}
  {==}

def Laws.no_move_writes_nothing(w, none):
  match w:
    case AR.World{+a, listing, _locks}:
      %Equal.sym(List<&2, U.Swap>, AR.swaps(a), [], none)
        : {Mvs.writes(_, listing, AR.dep(a)) == [] : List<&2, P.Effect>}
      {==}

def Laws.no_move_keeps_listing(_listing):
  {==}

def Laws.add_rewrites_imports(ss, at, text, i, old, new, own, ok, to, hit):
  %Equal.sym(Bool, String.starts_with(at, ".ez/"), False{}, own)
    : {String.starts_with(D2.line.at(String.lines(Mvs.next.at(_, ss, text)), i), U.reimport.head(new)) == True{}
      : Bool}
  L1.rewrite_names_new(ss, text, i, old, new, ok, to, hit)

def Laws.add_leaves_other_lines(ss, at, text, i, own, ok, miss):
  %Equal.sym(Bool, String.starts_with(at, ".ez/"), False{}, own)
    : {D2.line.at(String.lines(Mvs.next.at(_, ss, text)), i) == D2.line.at(String.lines(text), i) : String}
  L2.rewrite_keeps_other_lines(ss, text, i, ok, miss)

def Laws.add_leaves_packages(ss, at, text, ez):
  %Equal.sym(Bool, String.starts_with(at, ".ez/"), True{}, ez) : {Mvs.next.at(_, ss, text) == text : String}
  {==}

def Laws.add_listing_next(_ss, _at, _text, _tl):
  {==}

def Laws.add_writes_changed(ss, at, text, tl, ne):
  %Equal.sym(Bool, String.eq(Mvs.next(at, ss, text), text), False{}, ne)
    : {Mvs.write(_, at, Mvs.next(at, ss, text), Mvs.writes.of(ss, tl))
      == P.Write{at, Mvs.next(at, ss, text)} <> Mvs.writes.of(ss, tl) : List<&2, P.Effect>}
  {==}

# LAW: a file none of whose lines names what moved holds what it held,
# whether or not it is a package's
law next_unnamed:
  for package: Bool
  for +ss: List<&2, U.Swap>
  for +text: String
  for none: {L2.names.none.all(ss, String.lines(text)) == True{} : Bool}
  {Mvs.next.at(package, ss, text) == text : String}

def next_unnamed(package, ss, text, none):
  match package:
    case True{}:
      {==}
    case False{}:
      L2.rewrite_nothing_named(ss, text, none)

def Laws.add_skips_unnamed(ss, at, text, tl, none):
  %Equal.sym(String, Mvs.next(at, ss, text), text, next_unnamed(String.starts_with(at, ".ez/"), ss, text, none))
    : {Mvs.write(String.eq(_, text), at, _, Mvs.writes.of(ss, tl)) == Mvs.writes.of(ss, tl) : List<&2, P.Effect>}
  %Equal.sym(Bool, String.eq(text, text), True{}, Eq.string_eq_self(text))
    : {Mvs.write(_, at, text, Mvs.writes.of(ss, tl)) == Mvs.writes.of(ss, tl) : List<&2, P.Effect>}
  {==}

# LAW: the left half of an `or` that answered False
law or_left:
  for a: Bool
  for b: Bool
  for e: {Bool.or(a, b) == False{} : Bool}
  {a == False{} : Bool}

def or_left(a, _b, e):
  match a:
    case False{}:
      {==}
    case True{}:
      Eq.bit.absurd2(&2, {True{} == False{} : Bool}, e)

# LAW: and the right half
law or_right:
  for a: Bool
  for b: Bool
  for e: {Bool.or(a, b) == False{} : Bool}
  {b == False{} : Bool}

def or_right(a, b, e):
  match a:
    case False{}:
      e
    case True{}:
      Eq.bit.absurd2(&2, {b == False{} : Bool}, e)

# LAW: a file at another path, written or not, leaves a path as the rest do
law write_misses:
  for same: Bool
  for +p: String
  for +text: String
  for +rest: List<&2, P.Effect>
  for +at: String
  for +ne: {String.eq(p, at) == False{} : Bool}
  for +kept: {P.put.in(rest, at) == P.Kept{} : P.Wrote}
  {P.put.in(Mvs.write(same, p, text, rest), at) == P.Kept{} : P.Wrote}

def write_misses(same, p, text, rest, at, ne, kept):
  match same:
    case True{}:
      kept
    case False{}:
      %Equal.sym(P.Wrote, P.put.in(rest, at), P.Kept{}, kept)
        : {P.put.one(P.Write{p, text}, at, _) == P.Kept{} : P.Wrote}
      %Equal.sym(Bool, String.eq(p, at), False{}, ne)
        : {Bool.pick(P.Wrote, _, P.Put{text}, P.Kept{}) == P.Kept{} : P.Wrote}
      {==}

def Laws.add_writes_only_listed(ss, fs, at, miss):
  match fs:
    case []:
      {==}
    case W.Source{+p, +text} <> +tl:
      write_misses(String.eq(Mvs.next(p, ss, text), text), p, Mvs.next(p, ss, text), Mvs.writes.of(ss, tl), at,
        or_left(String.eq(p, at), Laws.listed(tl, at), miss),
        Laws.add_writes_only_listed(ss, tl, at, or_right(String.eq(p, at), Laws.listed(tl, at), miss)))
