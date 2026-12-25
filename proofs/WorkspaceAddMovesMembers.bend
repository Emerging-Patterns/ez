# proofs of laws/WorkspaceAddMovesMembers.bend
import Base
import ../src/check/eq.bend as Eq
import ../src/check/str.bend as Str
import ../src/ez/named.bend as Named
import ../src/pkg/path.bend as Path
import ../src/ledger/manifest.bend as M
import ../src/ledger/render.bend as Rend
import ../src/ledger/upgrade.bend as U
import ../src/lock/plan.bend as P
import ../src/lock/book.bend as Book
import ../src/lock/asks.bend as Asks
import ../src/add/moves.bend as Mvs
import ../src/ws/workspace.bend as WWorkspace
import ../src/ws/joint.bend as J
import ../src/ws/up.bend as UUp
import ../src/ws/spread.bend as Sp
import ../laws/WorkspaceAddMovesMembers.bend as Laws
import ./lemmas/AsksReadBack.bend as M9

# ---------------------------------------------------------------------------
# one entry

def Laws.repin_hub(_dir, key, oh, oe, on, name, nh, ne, nn, full, part):
  %Equal.sym(Bool, String.is_empty(Named.hub.part(nn)), False{}, full)
    : {Sp.repin.put(Bool.and(Bool.not(_), String.eq(Named.hub.part(on), Named.hub.part(nn))),
        M.Dep{key, oh, oe, M.Hub{on}}, M.Hub{nn}, M.Dep{name, nh, ne, M.Hub{nn}}) == M.Dep{key, nh, ne, M.Hub{nn}}
      : M.Dep}
  %Equal.sym(Bool, String.eq(Named.hub.part(on), Named.hub.part(nn)), True{}, part)
    : {Sp.repin.put(_, M.Dep{key, oh, oe, M.Hub{on}}, M.Hub{nn}, M.Dep{name, nh, ne, M.Hub{nn}})
      == M.Dep{key, nh, ne, M.Hub{nn}} : M.Dep}
  {==}

def Laws.repin_other_hub(_dir, key, oh, oe, on, name, nh, ne, nn, part):
  %Equal.sym(Bool, Sp.part.eq(Named.hub.part(on), Named.hub.part(nn)), False{},
    Equal.trans(Bool, Sp.part.eq(Named.hub.part(on), Named.hub.part(nn)),
      Bool.and(Bool.not(String.is_empty(Named.hub.part(nn))), False{}), False{},
      Equal.cong(Bool, Bool, b => Bool.and(Bool.not(String.is_empty(Named.hub.part(nn))), b),
        String.eq(Named.hub.part(on), Named.hub.part(nn)), False{}, part),
      Str.and_false(Bool.not(String.is_empty(Named.hub.part(nn))))))
    : {Sp.repin.put(_, M.Dep{key, oh, oe, M.Hub{on}}, M.Hub{nn}, M.Dep{name, nh, ne, M.Hub{nn}})
      == M.Dep{key, oh, oe, M.Hub{on}} : M.Dep}
  {==}

def Laws.repin_git(
  dir,
  key,
  oh,
  entry,
  url,
  rev,
  tag,
  root,
  nar,
  vend,
  name,
  nh,
  nu,
  nrev,
  ntag,
  nroot,
  nnar,
  nvend,
  same
):
  %Equal.sym(Bool, String.eq(Path.anchor(dir, url), nu), True{}, same)
    : {Sp.repin.put(Bool.and(_, String.eq(entry, entry)), M.Dep{key, oh, entry, M.Git{url, rev, tag, root, nar, vend}},
        M.Git{url, nrev, ntag, nroot, nnar, vend}, M.Dep{name, nh, entry, M.Git{nu, nrev, ntag, nroot, nnar, nvend}})
      == M.Dep{key, nh, entry, M.Git{url, nrev, ntag, nroot, nnar, vend}} : M.Dep}
  %Equal.sym(Bool, String.eq(entry, entry), True{}, Eq.string_eq_self(entry))
    : {Sp.repin.put(_, M.Dep{key, oh, entry, M.Git{url, rev, tag, root, nar, vend}},
        M.Git{url, nrev, ntag, nroot, nnar, vend}, M.Dep{name, nh, entry, M.Git{nu, nrev, ntag, nroot, nnar, nvend}})
      == M.Dep{key, nh, entry, M.Git{url, nrev, ntag, nroot, nnar, vend}} : M.Dep}
  {==}

def Laws.repin_other_git(
  dir,
  key,
  oh,
  oe,
  url,
  rev,
  tag,
  root,
  nar,
  vend,
  name,
  nh,
  ne,
  nu,
  nrev,
  ntag,
  nroot,
  nnar,
  nvend,
  other
):
  %Equal.sym(Bool, String.eq(Path.anchor(dir, url), nu), False{}, other)
    : {Sp.repin.put(Bool.and(_, String.eq(oe, ne)), M.Dep{key, oh, oe, M.Git{url, rev, tag, root, nar, vend}},
        M.Git{url, nrev, ntag, nroot, nnar, vend}, M.Dep{name, nh, ne, M.Git{nu, nrev, ntag, nroot, nnar, nvend}})
      == M.Dep{key, oh, oe, M.Git{url, rev, tag, root, nar, vend}} : M.Dep}
  {==}

def Laws.repin_member(_dir, _key, _oh, _oe, _path, _named, _dep):
  {==}

# LAW: an entry keeps its key whether or not it takes what the add records
law put_key:
  for hit: Bool
  for +own: M.Dep
  for src: M.Source
  for dep: M.Dep
  {M.dep.name(Sp.repin.put(hit, own, src, dep)) == M.dep.name(own) : String}

def put_key(hit, own, _src, dep):
  match hit:
    case False{}:
      {==}
    case True{}:
      match own:
        case M.Dep{_k, _h, _e, _s}:
          match dep:
            case M.Dep{_n, _nh, _ne, _ns}:
              {==}

# LAW: a hub package's entry keeps its key
law hub_key:
  for src: M.Source
  for +named: String
  for +own: M.Dep
  for +dep: M.Dep
  {M.dep.name(Sp.repin.hub(src, named, own, dep)) == M.dep.name(own) : String}

def hub_key(src, named, own, dep):
  match src:
    case M.Hub{+nv}:
      put_key(Sp.part.eq(Named.hub.part(named), Named.hub.part(nv)), own, M.Hub{nv}, dep)
    case M.Git{_u, _r, _t, _o, _n, _v}:
      {==}
    case M.Member{_p, _n}:
      {==}

# LAW: and so does a git source's
law git_key:
  for src: M.Source
  for +at: String
  for +own: M.Dep
  for +dep: M.Dep
  {M.dep.name(Sp.repin.git(src, at, own, dep)) == M.dep.name(own) : String}

def git_key(src, at, own, dep):
  match src:
    case M.Hub{_nv}:
      {==}
    case M.Git{+u, +r, +t, +o, +n, +v}:
      put_key(Bool.and(String.eq(at, u), String.eq(M.dep.entry(own), M.dep.entry(dep))), own,
        UUp.source.back(M.source.dep(own), M.Git{u, r, t, o, n, v}), dep)
    case M.Member{_p, _n}:
      {==}

# LAW: whatever the entry's source is
law src_key:
  for src: M.Source
  for +dir: String
  for +own: M.Dep
  for +dep: M.Dep
  {M.dep.name(Sp.repin.src(src, dir, own, dep)) == M.dep.name(own) : String}

def src_key(src, dir, own, dep):
  match src:
    case M.Hub{+nv}:
      hub_key(M.source.dep(dep), nv, own, dep)
    case M.Git{+u, _r, _t, _o, _n, _v}:
      git_key(M.source.dep(dep), Path.anchor(dir, u), own, dep)
    case M.Member{_p, _n}:
      {==}

def Laws.repin_keeps_key(dir, own, dep):
  src_key(M.source.dep(own), dir, own, dep)

# ---------------------------------------------------------------------------
# one ledger

# LAW: no name part is the one of an entry that names nothing
law part_blank:
  for part: String
  {Bool.and(Bool.not(String.is_empty(part)), String.eq("", part)) == False{} : Bool}

def part_blank(part):
  match part:
    case SNil{}:
      {==}
    case SCon{_c, _t}:
      {==}

# LAW: an entry that is not there is not moved
law blank_stays:
  for src: M.Source
  for +dep: M.Dep
  {Sp.repin.hub(src, "", M.Dep{"", "", "", M.Hub{""}}, dep) == M.Dep{"", "", "", M.Hub{""}} : M.Dep}

def blank_stays(src, dep):
  match src:
    case M.Hub{+nv}:
      %Equal.sym(Bool, Bool.and(Bool.not(String.is_empty(Named.hub.part(nv))), String.eq("", Named.hub.part(nv))),
        False{}, part_blank(Named.hub.part(nv)))
        : {Sp.repin.put(_, M.Dep{"", "", "", M.Hub{""}}, M.Hub{nv}, dep) == M.Dep{"", "", "", M.Hub{""}} : M.Dep}
      {==}
    case M.Git{_u, _r, _t, _o, _n, _v}:
      {==}
    case M.Member{_p, _n}:
      {==}

# LAW: the entry a search picks, moved, is the moved one it picks
law pick_repin:
  for hit: Bool
  for +dir: String
  for +own: M.Dep
  for +rest: M.Dep
  for +dep: M.Dep
  {M.find.pick(hit, Sp.repin(dir, own, dep), Sp.repin(dir, rest, dep))
    == Sp.repin(dir, M.find.pick(hit, own, rest), dep) : M.Dep}

def pick_repin(hit, _dir, _own, _rest, _dep):
  match hit:
    case True{}:
      {==}
    case False{}:
      {==}

def Laws.ledger_repins_each(dir, ds, dep, key):
  match ds:
    case []:
      Equal.sym(M.Dep, Sp.repin(dir, M.Dep{"", "", "", M.Hub{""}}, dep), M.Dep{"", "", "", M.Hub{""}},
        blank_stays(M.source.dep(dep), dep))
    case +hd <> +tl:
      %Equal.sym(M.Dep, M.find.at(hd, M.find(tl, key), key),
        M.find.pick(String.eq(M.dep.name(hd), key), hd, M.find(tl, key)), M9.find_at(hd, M.find(tl, key), key))
        : {M.find.at(Sp.repin(dir, hd, dep), M.find(Sp.repins(dir, tl, dep), key), key) == Sp.repin(dir, _, dep)
          : M.Dep}
      %Equal.sym(M.Dep, M.find.at(Sp.repin(dir, hd, dep), M.find(Sp.repins(dir, tl, dep), key), key),
        M.find.pick(String.eq(M.dep.name(Sp.repin(dir, hd, dep)), key), Sp.repin(dir, hd, dep),
          M.find(Sp.repins(dir, tl, dep), key)),
        M9.find_at(Sp.repin(dir, hd, dep), M.find(Sp.repins(dir, tl, dep), key), key))
        : {_ == Sp.repin(dir, M.find.pick(String.eq(M.dep.name(hd), key), hd, M.find(tl, key)), dep) : M.Dep}
      %Equal.sym(String, M.dep.name(Sp.repin(dir, hd, dep)), M.dep.name(hd), Laws.repin_keeps_key(dir, hd, dep))
        : {M.find.pick(String.eq(_, key), Sp.repin(dir, hd, dep), M.find(Sp.repins(dir, tl, dep), key))
          == Sp.repin(dir, M.find.pick(String.eq(M.dep.name(hd), key), hd, M.find(tl, key)), dep) : M.Dep}
      %Equal.sym(M.Dep, M.find(Sp.repins(dir, tl, dep), key), Sp.repin(dir, M.find(tl, key), dep),
        Laws.ledger_repins_each(dir, tl, dep, key))
        : {M.find.pick(String.eq(M.dep.name(hd), key), Sp.repin(dir, hd, dep), _)
          == Sp.repin(dir, M.find.pick(String.eq(M.dep.name(hd), key), hd, M.find(tl, key)), dep) : M.Dep}
      pick_repin(String.eq(M.dep.name(hd), key), dir, hd, M.find(tl, key), dep)

def Laws.ledger_keeps_rest(_dir, _name, _entry, _bin, _hub, _pubas, _pubver, _ds, _ts, _dep):
  {==}

def Laws.member_same_keeps_bytes(dir, book, dep, mm, rd, same):
  %Equal.sym(M.Read, Book.read(book), M.Good{mm}, rd)
    : {Sp.book.read(_, dir, book, dep, m => Rend.show(m)) == book : Book.Book}
  %Equal.sym(Bool, String.eq(Rend.show(Sp.repin.ledger(dir, mm, dep)), Rend.show(mm)), True{}, same)
    : {Sp.book.put(_, book, Asks.book(Asks.show(Asks.written(Some{book}), Sp.repin.ledger(dir, mm, dep)),
      Sp.repin.ledger(dir, mm, dep))) == book : Book.Book}
  {==}

def Laws.member_moved_rendered(dir, book, dep, mm, rd, moved):
  %Equal.sym(M.Read, Book.read(book), M.Good{mm}, rd)
    : {Sp.book.read(_, dir, book, dep, m => Rend.show(m))
      == Asks.book(Asks.show(Asks.written(Some{book}), Sp.repin.ledger(dir, mm, dep)),
      Sp.repin.ledger(dir, mm, dep)) : Book.Book}
  %Equal.sym(Bool, String.eq(Rend.show(Sp.repin.ledger(dir, mm, dep)), Rend.show(mm)), False{}, moved)
    : {Sp.book.put(_, book, Asks.book(Asks.show(Asks.written(Some{book}), Sp.repin.ledger(dir, mm, dep)),
      Sp.repin.ledger(dir, mm, dep)))
      == Asks.book(Asks.show(Asks.written(Some{book}), Sp.repin.ledger(dir, mm, dep)),
      Sp.repin.ledger(dir, mm, dep)) : Book.Book}
  {==}

# ---------------------------------------------------------------------------
# every ledger under the root

def Laws.found_member(dirs, at, book, tl, dep, ledger, own, yes):
  %Equal.sym(Maybe<&2, WWorkspace.Ledger>, WWorkspace.ledger.of(at, Book.text(book)), Some{ledger}, own)
    : {Sp.found.at(_, dirs, at, book, dep) <> Sp.founds(tl, dirs, dep)
      == J.Found{at, Sp.member.book(WWorkspace.segs.text(WWorkspace.ledger.dir(ledger)), book, dep)}
        <> Sp.founds(tl, dirs, dep) : List<&2, J.Found>}
  %Equal.sym(Bool, WWorkspace.has(dirs, WWorkspace.ledger.dir(ledger)), True{}, yes)
    : {Sp.found.put(_, WWorkspace.segs.text(WWorkspace.ledger.dir(ledger)), at, book, dep) <> Sp.founds(tl, dirs, dep)
      == J.Found{at, Sp.member.book(WWorkspace.segs.text(WWorkspace.ledger.dir(ledger)), book, dep)}
        <> Sp.founds(tl, dirs, dep) : List<&2, J.Found>}
  {==}

def Laws.found_other(dirs, at, book, tl, dep, ledger, own, no):
  %Equal.sym(Maybe<&2, WWorkspace.Ledger>, WWorkspace.ledger.of(at, Book.text(book)), Some{ledger}, own)
    : {Sp.found.at(_, dirs, at, book, dep) <> Sp.founds(tl, dirs, dep)
      == J.Found{at, book} <> Sp.founds(tl, dirs, dep) : List<&2, J.Found>}
  %Equal.sym(Bool, WWorkspace.has(dirs, WWorkspace.ledger.dir(ledger)), False{}, no)
    : {Sp.found.put(_, WWorkspace.segs.text(WWorkspace.ledger.dir(ledger)), at, book, dep) <> Sp.founds(tl, dirs, dep)
      == J.Found{at, book} <> Sp.founds(tl, dirs, dep) : List<&2, J.Found>}
  {==}

def Laws.ledger_written(name, at, old, new, rest, ne):
  %Equal.sym(Bool, String.eq(new, old), False{}, ne)
    : {Sp.write.put(_, name, at, new, rest) == P.Write{at, new} <> (P.Say{Sp.says(name, at)} <> rest)
      : List<&2, P.Effect>}
  {==}

def Laws.ledger_not_written(name, at, text, rest):
  %Equal.sym(Bool, String.eq(text, text), True{}, Eq.string_eq_self(text))
    : {Sp.write.put(_, name, at, text, rest) == rest : List<&2, P.Effect>}
  {==}

def Laws.founds_written(_name, _at, _old, _new, _os, _ns):
  {==}

# ---------------------------------------------------------------------------
# the imports

def Laws.ledger_moves_imports(_dir, _own, _tl, _dep):
  {==}

# LAW: an `or` with a half that answered True is True
law or_true:
  for a: Bool
  {Bool.or(a, True{}) == True{} : Bool}

def or_true(a):
  match a:
    case True{}:
      {==}
    case False{}:
      {==}

# LAW: a move put in front of others, or not, keeps every one of them
law put_keeps:
  for held: Bool
  for +hd: U.Swap
  for +rest: List<&2, U.Swap>
  for +sw: U.Swap
  for +yes: {Mvs.has(rest, sw) == True{} : Bool}
  {Mvs.has(Mvs.join.put(held, hd, rest), sw) == True{} : Bool}

def put_keeps(held, hd, rest, sw, yes):
  match held:
    case True{}:
      yes
    case False{}:
      %Equal.sym(Bool, Mvs.has(rest, sw), True{}, yes) : {Bool.or(Mvs.same(hd, sw), _) == True{} : Bool}
      or_true(Mvs.same(hd, sw))

def Laws.join_keeps_rest(ss, rest, sw, held):
  match ss:
    case []:
      held
    case +hd <> +tl:
      put_keeps(Mvs.has(Mvs.join(tl, rest), hd), hd, Mvs.join(tl, rest), sw, Laws.join_keeps_rest(tl, rest, sw, held))

# LAW: two moves that compare as one are one
law same_eq:
  for +a: U.Swap
  for +b: U.Swap
  for +e: {Mvs.same(a, b) == True{} : Bool}
  {a == b : U.Swap}

def same_eq(a, b, e):
  match a:
    case U.Swap{+ao, +an}:
      match b:
        case U.Swap{+bo, +bn}:
          Equal.trans(U.Swap, U.Swap{ao, an}, U.Swap{bo, an}, U.Swap{bo, bn},
            Equal.cong(String, U.Swap, x => U.Swap{x, an}, ao, bo,
              Str.string_eq_true(ao, bo, Eq.and.left(String.eq(ao, bo), String.eq(an, bn), e))),
            Equal.cong(String, U.Swap, x => U.Swap{bo, x}, an, bn,
              Str.string_eq_true(an, bn, Eq.and.right(String.eq(ao, bo), String.eq(an, bn), e))))

# LAW: a move put in front of others is held, by them when they held it
law put_holds:
  for held: Bool
  for +hd: U.Swap
  for +rest: List<&2, U.Swap>
  for +sw: U.Swap
  for eh: {Mvs.has(rest, hd) == held : Bool}
  for +one: {Mvs.same(hd, sw) == True{} : Bool}
  {Mvs.has(Mvs.join.put(held, hd, rest), sw) == True{} : Bool}

def put_holds(held, hd, rest, sw, eh, one):
  match held:
    case True{}:
      %same_eq(hd, sw, one) : {Mvs.has(rest, _) == True{} : Bool}
      eh
    case False{}:
      %Equal.sym(Bool, Mvs.same(hd, sw), True{}, one) : {Bool.or(_, Mvs.has(rest, sw)) == True{} : Bool}
      {==}

# LAW: a move of the joined list is held, whichever of its moves it is, when
# the join of the moves after the first holds each of them
law join_holds_arm:
  for one: Bool
  for +hd: U.Swap
  for +tl: List<&2, U.Swap>
  for +rest: List<&2, U.Swap>
  for +sw: U.Swap
  for +eo: {Mvs.same(hd, sw) == one : Bool}
  for held: {Bool.or(one, Mvs.has(tl, sw)) == True{} : Bool}
  for ih: {Mvs.has(tl, sw) == True{} : Bool} -> {Mvs.has(Mvs.join(tl, rest), sw) == True{} : Bool}
  {Mvs.has(Mvs.join(hd <> tl, rest), sw) == True{} : Bool}

def join_holds_arm(one, hd, tl, rest, sw, eo, held, ih):
  match one:
    case True{}:
      put_holds(Mvs.has(Mvs.join(tl, rest), hd), hd, Mvs.join(tl, rest), sw, {==}, eo)
    case False{}:
      put_keeps(Mvs.has(Mvs.join(tl, rest), hd), hd, Mvs.join(tl, rest), sw, ih(held))

def Laws.join_holds_each(ss, rest, sw, held):
  match ss:
    case []:
      Eq.bit.absurd(&2, {Mvs.has(Mvs.join([], rest), sw) == True{} : Bool}, held)
    case +hd <> +tl:
      join_holds_arm(Mvs.same(hd, sw), hd, tl, rest, sw, {==}, held, e => Laws.join_holds_each(tl, rest, sw, e))
