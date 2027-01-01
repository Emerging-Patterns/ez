# proofs of laws/LockNamesDoubledPackages.bend
import Base
import ../src/check/eq.bend as Eq
import ../src/check/str.bend as Str
import ../src/doctor/kept.bend as Kept
import ../src/doctor/world.bend as DW
import ../src/ledger/manifest.bend as M
import ../src/lock/heard.bend as H
import ../src/ez/named.bend as Named
import ../src/lock/lock.bend as L
import ../src/lock/plan.bend as P
import ../src/lock/world.bend as W
import ../src/relock/relock.bend as R
import ../src/tree/plan.bend as TP
import ../src/ws/up.bend as U
import ../src/versions/beside.bend as B
import ../src/versions/versions.bend as V
import ../src/versions/said.bend as Said
import ../laws/LockHoldsEveryImport.bend as Held
import ../laws/LockNamesDoubledPackages.bend as Laws
import ./lemmas/WalkReach.bend as Walk
import ./lemmas/MadeLockFacts.bend as Made
import ./lemmas/PlanEffectFacts.bend as Put

# ---------------------------------------------------------------------------
# a list of names, kept in part

# LAW: a name kept ahead of a list is in it, and what is in the list stays
law keep_shows:
  for kept: Bool
  for +on: String
  for +oh: String
  for +ns: List<&2, L.Name>
  for +nv: String
  for +hash: String
  for +e: {Bool.or(Bool.and(kept, Bool.and(String.eq(on, nv), String.eq(oh, hash))), Laws.named(ns, nv, hash))
    == True{} : Bool}
  {Laws.named(V.keep(kept, L.Name{on, oh}, ns), nv, hash) == True{} : Bool}

def keep_shows(kept, _on, _oh, _ns, _nv, _hash, e):
  match kept:
    case True{}:
      e
    case False{}:
      e

# LAW: and nothing else is in it
law keep_shown:
  for kept: Bool
  for +on: String
  for +oh: String
  for +ns: List<&2, L.Name>
  for +nv: String
  for +hash: String
  for +e: {Laws.named(V.keep(kept, L.Name{on, oh}, ns), nv, hash) == True{} : Bool}
  {Bool.or(Bool.and(kept, Bool.and(String.eq(on, nv), String.eq(oh, hash))), Laws.named(ns, nv, hash))
    == True{} : Bool}

def keep_shown(kept, _on, _oh, _ns, _nv, _hash, e):
  match kept:
    case True{}:
      e
    case False{}:
      e

# LAW: the names whose package is one of these have each such name
law among_in:
  for ns: List<&2, L.Name>
  for +rs: List<&2, String>
  for +nv: String
  for +hash: String
  for +e: {Laws.named(ns, nv, hash) == True{} : Bool}
  for +h: {L.seen.holds(rs, hash) == True{} : Bool}
  {Laws.named(V.among(ns, rs), nv, hash) == True{} : Bool}

def among_in(ns, rs, nv, hash, e, h):
  match ns:
    case []:
      e
    case L.Name{+on, +oh} <> +t:
      +hit = Bool.and(String.eq(on, nv), String.eq(oh, hash))
      +rest = Laws.named(V.among(t, rs), nv, hash)
      keep_shows(L.seen.holds(rs, oh), on, oh, V.among(t, rs), nv, hash,
        Walk.or_both(hit, Laws.named(t, nv, hash), Bool.or(Bool.and(L.seen.holds(rs, oh), hit), rest),
          +a => Walk.or_l(Bool.and(L.seen.holds(rs, oh), hit), rest,
            Str.and_true(L.seen.holds(rs, oh), hit,
              (%Equal.sym(String, oh, hash, Str.string_eq_true(oh, hash, Eq.and.right(String.eq(on, nv),
                String.eq(oh, hash), a))) : {L.seen.holds(rs, _) == True{} : Bool}
              h), a)),
          +b => Walk.or_r(Bool.and(L.seen.holds(rs, oh), hit), rest, among_in(t, rs, nv, hash, b, h)), e))

# LAW: and no other
law among_out:
  for ns: List<&2, L.Name>
  for +rs: List<&2, String>
  for +nv: String
  for +hash: String
  for +e: {Laws.named(V.among(ns, rs), nv, hash) == True{} : Bool}
  {Bool.and(Laws.named(ns, nv, hash), L.seen.holds(rs, hash)) == True{} : Bool}

def among_out(ns, rs, nv, hash, e):
  match ns:
    case []:
      Eq.bit.absurd(&2, {Bool.and(False{}, L.seen.holds(rs, hash)) == True{} : Bool}, e)
    case L.Name{+on, +oh} <> +t:
      +hit = Bool.and(String.eq(on, nv), String.eq(oh, hash))
      +there = Laws.named(t, nv, hash)
      +in = L.seen.holds(rs, hash)
      Walk.or_both(Bool.and(L.seen.holds(rs, oh), hit), Laws.named(V.among(t, rs), nv, hash),
        Bool.and(Bool.or(hit, there), in),
        +a => Str.and_true(Bool.or(hit, there), in,
          Walk.or_l(hit, there, Eq.and.right(L.seen.holds(rs, oh), hit, a)),
          (%Str.string_eq_true(oh, hash, Eq.and.right(String.eq(on, nv), String.eq(oh, hash),
            Eq.and.right(L.seen.holds(rs, oh), hit, a))) : {L.seen.holds(rs, _) == True{} : Bool}
          Eq.and.left(L.seen.holds(rs, oh), hit, a))),
        +b => Str.and_true(Bool.or(hit, there), in,
          Walk.or_r(hit, there, Eq.and.left(there, in, among_out(t, rs, nv, hash, b))),
          Eq.and.right(there, in, among_out(t, rs, nv, hash, b))),
        keep_shown(L.seen.holds(rs, oh), on, oh, V.among(t, rs), nv, hash, e))

# LAW: the names with another version have each such name
law doubled_in:
  for ns: List<&2, L.Name>
  for +all: List<&2, L.Name>
  for +nv: String
  for +hash: String
  for +e: {Laws.named(ns, nv, hash) == True{} : Bool}
  for +h: {V.rivals(all, L.Name{nv, hash}) == True{} : Bool}
  {Laws.named(V.doubled(ns, all), nv, hash) == True{} : Bool}

def doubled_in(ns, all, nv, hash, e, h):
  match ns:
    case []:
      e
    case L.Name{+on, +oh} <> +t:
      +hit = Bool.and(String.eq(on, nv), String.eq(oh, hash))
      +has = V.rivals(all, L.Name{on, oh})
      +rest = Laws.named(V.doubled(t, all), nv, hash)
      keep_shows(has, on, oh, V.doubled(t, all), nv, hash,
        Walk.or_both(hit, Laws.named(t, nv, hash), Bool.or(Bool.and(has, hit), rest),
          +a => Walk.or_l(Bool.and(has, hit), rest,
            Str.and_true(has, hit,
              (%Equal.sym(String, oh, hash, Str.string_eq_true(oh, hash,
                Eq.and.right(String.eq(on, nv), String.eq(oh, hash), a)))
                : {V.rivals(all, L.Name{on, _}) == True{} : Bool}
              %Equal.sym(String, on, nv, Str.string_eq_true(on, nv,
                Eq.and.left(String.eq(on, nv), String.eq(oh, hash), a)))
                : {V.rivals(all, L.Name{_, hash}) == True{} : Bool}
              h), a)),
          +b => Walk.or_r(Bool.and(has, hit), rest, doubled_in(t, all, nv, hash, b, h)), e))

# LAW: and no other
law doubled_out:
  for ns: List<&2, L.Name>
  for +all: List<&2, L.Name>
  for +nv: String
  for +hash: String
  for +e: {Laws.named(V.doubled(ns, all), nv, hash) == True{} : Bool}
  {Bool.and(Laws.named(ns, nv, hash), V.rivals(all, L.Name{nv, hash})) == True{} : Bool}

def doubled_out(ns, all, nv, hash, e):
  match ns:
    case []:
      Eq.bit.absurd(&2, {Bool.and(False{}, V.rivals(all, L.Name{nv, hash})) == True{} : Bool}, e)
    case L.Name{+on, +oh} <> +t:
      +hit = Bool.and(String.eq(on, nv), String.eq(oh, hash))
      +has = V.rivals(all, L.Name{on, oh})
      +there = Laws.named(t, nv, hash)
      +in = V.rivals(all, L.Name{nv, hash})
      Walk.or_both(Bool.and(has, hit), Laws.named(V.doubled(t, all), nv, hash), Bool.and(Bool.or(hit, there), in),
        +a => Str.and_true(Bool.or(hit, there), in,
          Walk.or_l(hit, there, Eq.and.right(has, hit, a)),
          (%Str.string_eq_true(oh, hash, Eq.and.right(String.eq(on, nv), String.eq(oh, hash),
            Eq.and.right(has, hit, a))) : {V.rivals(all, L.Name{nv, _}) == True{} : Bool}
          %Str.string_eq_true(on, nv, Eq.and.left(String.eq(on, nv), String.eq(oh, hash),
            Eq.and.right(has, hit, a))) : {V.rivals(all, L.Name{_, oh}) == True{} : Bool}
          Eq.and.left(has, hit, a))),
        +b => Str.and_true(Bool.or(hit, there), in,
          Walk.or_r(hit, there, Eq.and.left(there, in, doubled_out(t, all, nv, hash, b))),
          Eq.and.right(there, in, doubled_out(t, all, nv, hash, b))),
        keep_shown(has, on, oh, V.doubled(t, all), nv, hash, e))

# LAW: a list with another version of a name's package has a rival of it
law rivals_in:
  for ns: List<&2, L.Name>
  for +bn: String
  for +bh: String
  for +an: String
  for +ah: String
  for +e: {Laws.named(ns, bn, bh) == True{} : Bool}
  for +r: {V.rival(L.Name{bn, bh}, L.Name{an, ah}) == True{} : Bool}
  {V.rivals(ns, L.Name{an, ah}) == True{} : Bool}

def rivals_in(ns, bn, bh, an, ah, e, r):
  match ns:
    case []:
      e
    case L.Name{+on, +oh} <> +t:
      +one = V.rival(L.Name{on, oh}, L.Name{an, ah})
      +rest = V.rivals(t, L.Name{an, ah})
      Walk.or_both(Bool.and(String.eq(on, bn), String.eq(oh, bh)), Laws.named(t, bn, bh),
        L.any.step(one, _u => rest),
        +a => (%Equal.sym(Bool, one, True{},
            (%Equal.sym(String, oh, bh,
              Str.string_eq_true(oh, bh, Eq.and.right(String.eq(on, bn), String.eq(oh, bh), a)))
              : {V.rival(L.Name{on, _}, L.Name{an, ah}) == True{} : Bool}
            %Equal.sym(String, on, bn, Str.string_eq_true(on, bn, Eq.and.left(String.eq(on, bn), String.eq(oh, bh), a)))
              : {V.rival(L.Name{_, bh}, L.Name{an, ah}) == True{} : Bool}
            r)) : {L.any.step(_, _u => rest) == True{} : Bool}
          {==}),
        +b => Walk.any_r(one, rest, rivals_in(t, bn, bh, an, ah, b, r)), e)

# ---------------------------------------------------------------------------
# strings compared the other way round

# LAW: two strings that differ differ the other way round
law differ_back:
  for differ: Bool
  for +a: String
  for +b: String
  for eb: {String.eq(b, a) == differ : Bool}
  for no: {String.eq(a, b) == False{} : Bool}
  {String.eq(b, a) == False{} : Bool}

def differ_back(differ, a, b, eb, no):
  match differ:
    case False{}:
      eb
    case True{}:
      Eq.bit.absurd2(&2, {String.eq(b, a) == False{} : Bool},
        Equal.trans(Bool, True{}, String.eq(a, a), False{}, Equal.sym(Bool, String.eq(a, a), True{},
          Eq.string_eq_self(a)),
          (%Str.string_eq_true(b, a, eb) : {String.eq(a, _) == False{} : Bool}
          no)))

# LAW: and two that are the same are the same
law same_back:
  for +a: String
  for +b: String
  for e: {String.eq(a, b) == True{} : Bool}
  {String.eq(b, a) == True{} : Bool}

def same_back(a, b, e):
  %Str.string_eq_true(a, b, e) : {String.eq(_, a) == True{} : Bool}
  Eq.string_eq_self(a)

# ---------------------------------------------------------------------------
# what is shown

# LAW: the versions made of some names show those names
law imported_shows:
  for xs: List<&2, L.Name>
  for +ns: List<&2, L.Name>
  for +js: List<&2, W.Judged>
  for +mine: List<&2, String>
  for +rs: List<&2, String>
  for +nv: String
  for +hash: String
  {Laws.shown(V.imported(xs, ns, js, mine, rs), nv, hash) == Laws.named(xs, nv, hash) : Bool}

def imported_shows(xs, ns, js, mine, rs, nv, hash):
  match xs:
    case []:
      {==}
    case L.Name{+on, +oh} <> +t:
      Equal.cong(Bool, Bool, r => Bool.or(Bool.and(String.eq(on, nv), String.eq(oh, hash)), r),
        Laws.shown(V.imported(t, ns, js, mine, rs), nv, hash), Laws.named(t, nv, hash),
        imported_shows(t, ns, js, mine, rs, nv, hash))

# LAW: so what is found among some names is those of the program that have
# another version there
law found_shows:
  for ds: List<&2, L.Name>
  for +ns: List<&2, L.Name>
  for +fs: List<&2, W.Source>
  for +js: List<&2, W.Judged>
  for +nv: String
  for +hash: String
  for +read: {String.is_empty(P.walk.why(V.walked(ns, fs, js))) == True{} : Bool}
  {Laws.shown(V.found(ds, ns, fs, _u => js), nv, hash)
    == Laws.named(V.doubled(V.among(ds, V.reached(ns, fs, js)), V.among(ds, V.reached(ns, fs, js))), nv, hash) : Bool}

def found_shows(ds, ns, fs, js, nv, hash, read):
  match ds:
    case []:
      {==}
    case +h <> +t:
      +hs = V.among(h <> t, V.reached(ns, fs, js))
      %Equal.sym(Bool, String.is_empty(P.walk.why(V.walked(ns, fs, js))), True{}, read)
        : {Laws.shown(V.made(_, h <> t, ns, js, V.own(fs, ns), V.reached(ns, fs, js)), nv, hash)
          == Laws.named(V.doubled(hs, hs), nv, hash) : Bool}
      imported_shows(V.doubled(hs, hs), ns, js, V.own(fs, ns), V.reached(ns, fs, js), nv, hash)

# LAW: a version shown of a walk is one of the names there twice
law made_shown:
  for read: Bool
  for +ds: List<&2, L.Name>
  for +ns: List<&2, L.Name>
  for +js: List<&2, W.Judged>
  for +mine: List<&2, String>
  for +rs: List<&2, String>
  for +nv: String
  for +hash: String
  for e: {Laws.shown(V.made(read, ds, ns, js, mine, rs), nv, hash) == True{} : Bool}
  {Laws.named(V.doubled(V.among(ds, rs), V.among(ds, rs)), nv, hash) == True{} : Bool}

def made_shown(read, ds, ns, js, mine, rs, nv, hash, e):
  match read:
    case True{}:
      +hs = V.among(ds, rs)
      Equal.trans(Bool, Laws.named(V.doubled(hs, hs), nv, hash),
        Laws.shown(V.imported(V.doubled(hs, hs), ns, js, mine, rs), nv, hash), True{},
        Equal.sym(Bool, Laws.shown(V.imported(V.doubled(hs, hs), ns, js, mine, rs), nv, hash),
          Laws.named(V.doubled(hs, hs), nv, hash), imported_shows(V.doubled(hs, hs), ns, js, mine, rs, nv, hash)), e)
    case False{}:
      Eq.bit.absurd(&2, {Laws.named(V.doubled(V.among(ds, rs), V.among(ds, rs)), nv, hash) == True{} : Bool}, e)

law found_shown:
  for ds: List<&2, L.Name>
  for +ns: List<&2, L.Name>
  for +fs: List<&2, W.Source>
  for +js: List<&2, W.Judged>
  for +nv: String
  for +hash: String
  for e: {Laws.shown(V.found(ds, ns, fs, _u => js), nv, hash) == True{} : Bool}
  {Laws.named(V.doubled(V.among(ds, V.reached(ns, fs, js)), V.among(ds, V.reached(ns, fs, js))), nv, hash)
    == True{} : Bool}

def found_shown(ds, ns, fs, js, nv, hash, e):
  match ds:
    case []:
      e
    case +h <> +t:
      made_shown(String.is_empty(P.walk.why(V.walked(ns, fs, js))), h <> t, ns, js, V.own(fs, ns),
        V.reached(ns, fs, js), nv, hash, e)

def Laws.doubled_package_named(
  ns,
  fs,
  js,
  an,
  ah,
  bn,
  bh,
  all_read,
  a_locked,
  b_locked,
  a_there,
  b_there,
  one_name,
  two_packages
):
  +rs = V.reached(ns, fs, js)
  +ds = V.doubled(ns, ns)
  +hs = V.among(ds, rs)
  +ab = Str.and_true(String.eq(Named.hub.part(an), Named.hub.part(bn)), Bool.not(String.eq(ah, bh)), one_name,
    Equal.cong(Bool, Bool, b => Bool.not(b), String.eq(ah, bh), False{}, two_packages))
  +ba = Str.and_true(String.eq(Named.hub.part(bn), Named.hub.part(an)), Bool.not(String.eq(bh, ah)),
    same_back(Named.hub.part(an), Named.hub.part(bn), one_name),
    Equal.cong(Bool, Bool, b => Bool.not(b), String.eq(bh, ah), False{},
      differ_back(String.eq(bh, ah), ah, bh, {==}, two_packages)))
  +a_here = among_in(ds, rs, an, ah,
    doubled_in(ns, ns, an, ah, a_locked, rivals_in(ns, bn, bh, an, ah, b_locked, ba)), a_there)
  +b_here = among_in(ds, rs, bn, bh,
    doubled_in(ns, ns, bn, bh, b_locked, rivals_in(ns, an, ah, bn, bh, a_locked, ab)), b_there)
  Equal.trans(Bool, Laws.shown(V.versions(ns, fs, _u => js), an, ah), Laws.named(V.doubled(hs, hs), an, ah), True{},
    found_shows(ds, ns, fs, js, an, ah,
      Equal.cong(String, Bool, s => String.is_empty(s), P.walk.why(V.walked(ns, fs, js)), "", all_read)),
    doubled_in(hs, hs, an, ah, a_here, rivals_in(hs, bn, bh, an, ah, b_here, ba)))

# LAW: a list with a name kept ahead holds another version when the name is
# one, or the list does
law keep_another:
  for kept: Bool
  for +on: String
  for +oh: String
  for +ns: List<&2, L.Name>
  for +nv: String
  for +hash: String
  for +e: {V.rivals(V.keep(kept, L.Name{on, oh}, ns), L.Name{nv, hash}) == True{} : Bool}
  {Bool.or(Bool.and(kept, V.rival(L.Name{on, oh}, L.Name{nv, hash})), V.rivals(ns, L.Name{nv, hash}))
    == True{} : Bool}

def keep_another(kept, on, oh, ns, nv, hash, e):
  match kept:
    case True{}:
      +one = V.rival(L.Name{on, oh}, L.Name{nv, hash})
      +rest = V.rivals(ns, L.Name{nv, hash})
      Walk.any_both(one, rest, Bool.or(one, rest), a => Walk.or_l(one, rest, a), b => Walk.or_r(one, rest, b), e)
    case False{}:
      e

# LAW: another version among the names of the program is another the program
# holds
law rivals_another:
  for ns: List<&2, L.Name>
  for +rs: List<&2, String>
  for +nv: String
  for +hash: String
  for +e: {V.rivals(V.among(ns, rs), L.Name{nv, hash}) == True{} : Bool}
  {Laws.another(ns, rs, nv, hash) == True{} : Bool}

def rivals_another(ns, rs, nv, hash, e):
  match ns:
    case []:
      e
    case L.Name{+on, +oh} <> +t:
      +one = Bool.and(L.seen.holds(rs, oh), V.rival(L.Name{on, oh}, L.Name{nv, hash}))
      +rest = Laws.another(t, rs, nv, hash)
      Walk.or_both(one, V.rivals(V.among(t, rs), L.Name{nv, hash}), Bool.or(one, rest),
        a => Walk.or_l(one, rest, a),
        b => Walk.or_r(one, rest, rivals_another(t, rs, nv, hash, b)),
        keep_another(L.seen.holds(rs, oh), on, oh, V.among(t, rs), nv, hash, e))

# LAW: and one among fewer names is one among them all
law fewer_another:
  for ns: List<&2, L.Name>
  for +all: List<&2, L.Name>
  for +rs: List<&2, String>
  for +nv: String
  for +hash: String
  for +e: {Laws.another(V.doubled(ns, all), rs, nv, hash) == True{} : Bool}
  {Laws.another(ns, rs, nv, hash) == True{} : Bool}

law kept_another:
  for kept: Bool
  for +on: String
  for +oh: String
  for +ds: List<&2, L.Name>
  for +rs: List<&2, String>
  for +nv: String
  for +hash: String
  for +e: {Laws.another(V.keep(kept, L.Name{on, oh}, ds), rs, nv, hash) == True{} : Bool}
  {Bool.or(Bool.and(L.seen.holds(rs, oh), V.rival(L.Name{on, oh}, L.Name{nv, hash})), Laws.another(ds, rs, nv, hash))
    == True{} : Bool}

def kept_another(kept, on, oh, ds, rs, nv, hash, e):
  match kept:
    case True{}:
      e
    case False{}:
      Walk.or_r(Bool.and(L.seen.holds(rs, oh), V.rival(L.Name{on, oh}, L.Name{nv, hash})),
        Laws.another(ds, rs, nv, hash), e)

def fewer_another(ns, all, rs, nv, hash, e):
  match ns:
    case []:
      e
    case L.Name{+on, +oh} <> +t:
      +one = Bool.and(L.seen.holds(rs, oh), V.rival(L.Name{on, oh}, L.Name{nv, hash}))
      +rest = Laws.another(t, rs, nv, hash)
      Walk.or_both(one, Laws.another(V.doubled(t, all), rs, nv, hash), Bool.or(one, rest),
        a => Walk.or_l(one, rest, a),
        b => Walk.or_r(one, rest, fewer_another(t, all, rs, nv, hash, b)),
        kept_another(V.rivals(all, L.Name{on, oh}), on, oh, V.doubled(t, all), rs, nv, hash, e))

# LAW: a walk that did not read every package finds no version
law found_unread:
  for ds: List<&2, L.Name>
  for +ns: List<&2, L.Name>
  for +fs: List<&2, W.Source>
  for +js: List<&2, W.Judged>
  for unread: {String.is_empty(P.walk.why(V.walked(ns, fs, js))) == False{} : Bool}
  {V.found(ds, ns, fs, _u => js) == [] : List<&2, V.Version>}

def found_unread(ds, ns, fs, js, unread):
  match ds:
    case []:
      {==}
    case +h <> +t:
      %Equal.sym(Bool, String.is_empty(P.walk.why(V.walked(ns, fs, js))), False{}, unread)
        : {V.made(_, h <> t, ns, js, V.own(fs, ns), V.reached(ns, fs, js)) == [] : List<&2, V.Version>}
      {==}

def Laws.only_doubled_named(ns, fs, js, nv, hash, is_shown):
  +rs = V.reached(ns, fs, js)
  +ds = V.doubled(ns, ns)
  +hs = V.among(ds, rs)
  +nm : L.Name = L.Name{nv, hash}
  +both = doubled_out(hs, hs, nv, hash, found_shown(ds, ns, fs, js, nv, hash, is_shown))
  +here = among_out(ds, rs, nv, hash, Eq.and.left(Laws.named(hs, nv, hash), V.rivals(hs, nm), both))
  +locked = doubled_out(ns, ns, nv, hash, Eq.and.left(Laws.named(ds, nv, hash), L.seen.holds(rs, hash), here))
  Str.and_true(Laws.named(ns, nv, hash), Bool.and(L.seen.holds(rs, hash), Laws.another(ns, rs, nv, hash)),
    Eq.and.left(Laws.named(ns, nv, hash), V.rivals(ns, nm), locked),
    Str.and_true(L.seen.holds(rs, hash), Laws.another(ns, rs, nv, hash),
      Eq.and.right(Laws.named(ds, nv, hash), L.seen.holds(rs, hash), here),
      fewer_another(ns, ns, rs, nv, hash, rivals_another(ds, rs, nv, hash,
        Eq.and.right(Laws.named(hs, nv, hash), V.rivals(hs, nm), both)))))

def Laws.unread_program_quiet(ns, fs, js, unread):
  found_unread(V.doubled(ns, ns), ns, fs, js, unread)

# ---------------------------------------------------------------------------
# who imports them

# LAW: an answer is the same as itself
law same_self:
  for b: Bool
  {Laws.same(b, b) == True{} : Bool}

def same_self(b):
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

# LAW: nothing and nothing is nothing
law and_false:
  for b: Bool
  {Bool.and(b, False{}) == False{} : Bool}

def and_false(b):
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

# LAW: a thing and nothing said against it is the thing
law and_true:
  for b: Bool
  {Bool.and(b, True{}) == b : Bool}

def and_true(b):
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

# LAW: one package more to look through, once it is known whether it is the
# one asked about and whether it imports the version
law importer_put:
  for one: Bool
  for does: Bool
  for +h: String
  for +t: List<&2, String>
  for +rest: List<&2, String>
  for +ns: List<&2, L.Name>
  for +js: List<&2, W.Judged>
  for +hash: String
  for +pack: String
  for +e1: {String.eq(h, pack) == one : Bool}
  for +e2: {V.imports(ns, js, h, hash) == does : Bool}
  for +ih: {L.seen.holds(rest, pack) == Bool.and(L.seen.holds(t, pack), V.imports(ns, js, pack, hash)) : Bool}
  {L.seen.holds(V.pack.keep(does, h, rest), pack)
    == Bool.and(L.any.step(one, _u => L.seen.holds(t, pack)), V.imports(ns, js, pack, hash)) : Bool}

def importer_put(one, does, h, t, rest, ns, js, hash, pack, e1, e2, ih):
  match one does:
    case True{} True{}:
      %Equal.sym(Bool, String.eq(h, pack), True{}, e1)
        : {L.any.step(_, _u => L.seen.holds(rest, pack)) == Bool.and(True{}, V.imports(ns, js, pack, hash)) : Bool}
      %Str.string_eq_true(h, pack, e1) : {True{} == V.imports(ns, js, _, hash) : Bool}
      Equal.sym(Bool, V.imports(ns, js, h, hash), True{}, e2)
    case True{} False{}:
      +no = Equal.trans(Bool, V.imports(ns, js, pack, hash), V.imports(ns, js, h, hash), False{},
        (%Str.string_eq_true(h, pack, e1) : {V.imports(ns, js, _, hash) == V.imports(ns, js, h, hash) : Bool}
        {==}), e2)
      Equal.trans(Bool, L.seen.holds(rest, pack), False{}, V.imports(ns, js, pack, hash),
        Equal.trans(Bool, L.seen.holds(rest, pack), Bool.and(L.seen.holds(t, pack), V.imports(ns, js, pack, hash)),
          False{}, ih,
          (%Equal.sym(Bool, V.imports(ns, js, pack, hash), False{}, no)
            : {Bool.and(L.seen.holds(t, pack), _) == False{} : Bool}
          and_false(L.seen.holds(t, pack)))),
        Equal.sym(Bool, V.imports(ns, js, pack, hash), False{}, no))
    case False{} True{}:
      %Equal.sym(Bool, String.eq(h, pack), False{}, e1)
        : {L.any.step(_, _u => L.seen.holds(rest, pack))
          == Bool.and(L.seen.holds(t, pack), V.imports(ns, js, pack, hash)) : Bool}
      ih
    case False{} False{}:
      ih

# LAW: the importers of a version are the packages looked through that import
# it
law importers_exact:
  for ks: List<&2, String>
  for +ns: List<&2, L.Name>
  for +js: List<&2, W.Judged>
  for +hash: String
  for +pack: String
  {L.seen.holds(V.importers(ks, ns, js, hash), pack)
    == Bool.and(L.seen.holds(ks, pack), V.imports(ns, js, pack, hash)) : Bool}

def importers_exact(ks, ns, js, hash, pack):
  match ks:
    case []:
      {==}
    case +h <> +t:
      importer_put(String.eq(h, pack), V.imports(ns, js, h, hash), h, t, V.importers(t, ns, js, hash), ns, js, hash,
        pack, {==}, {==}, importers_exact(t, ns, js, hash, pack))

# LAW: so a version made of a name has the importers it should, once it is
# known whether it is the version asked about
law brought_here:
  for one: Bool
  for +oh: String
  for +hash: String
  for +pack: String
  for +ns: List<&2, L.Name>
  for +js: List<&2, W.Judged>
  for +rs: List<&2, String>
  for +e: {String.eq(oh, hash) == one : Bool}
  {Bool.or(Bool.not(one), Laws.same(L.seen.holds(V.importers(rs, ns, js, oh), pack),
    Bool.and(L.seen.holds(rs, pack), V.imports(ns, js, pack, hash)))) == True{} : Bool}

def brought_here(one, oh, hash, pack, ns, js, rs, e):
  match one:
    case False{}:
      {==}
    case True{}:
      +does = Bool.and(L.seen.holds(rs, pack), V.imports(ns, js, pack, hash))
      %Equal.sym(String, oh, hash, Str.string_eq_true(oh, hash, e))
        : {Laws.same(L.seen.holds(V.importers(rs, ns, js, _), pack), does) == True{} : Bool}
      %Equal.sym(Bool, L.seen.holds(V.importers(rs, ns, js, hash), pack), does, importers_exact(rs, ns, js, hash, pack))
        : {Laws.same(_, does) == True{} : Bool}
      same_self(does)

law imported_brought:
  for xs: List<&2, L.Name>
  for +ns: List<&2, L.Name>
  for +js: List<&2, W.Judged>
  for +mine: List<&2, String>
  for +rs: List<&2, String>
  for +hash: String
  for +pack: String
  {Laws.brought(V.imported(xs, ns, js, mine, rs), hash, pack,
    Bool.and(L.seen.holds(rs, pack), V.imports(ns, js, pack, hash))) == True{} : Bool}

def imported_brought(xs, ns, js, mine, rs, hash, pack):
  match xs:
    case []:
      {==}
    case L.Name{+on, +oh} <> +t:
      +does = Bool.and(L.seen.holds(rs, pack), V.imports(ns, js, pack, hash))
      Str.and_true(
        Bool.or(Bool.not(String.eq(oh, hash)), Laws.same(L.seen.holds(V.importers(rs, ns, js, oh), pack), does)),
        Laws.brought(V.imported(t, ns, js, mine, rs), hash, pack, does),
        brought_here(String.eq(oh, hash), oh, hash, pack, ns, js, rs, {==}),
        imported_brought(t, ns, js, mine, rs, hash, pack))

# LAW: so do the versions of a walk, whether it read every package or not
law made_brought:
  for read: Bool
  for +ds: List<&2, L.Name>
  for +ns: List<&2, L.Name>
  for +js: List<&2, W.Judged>
  for +mine: List<&2, String>
  for +rs: List<&2, String>
  for +hash: String
  for +pack: String
  {Laws.brought(V.made(read, ds, ns, js, mine, rs), hash, pack,
    Bool.and(L.seen.holds(rs, pack), V.imports(ns, js, pack, hash))) == True{} : Bool}

def made_brought(read, ds, ns, js, mine, rs, hash, pack):
  match read:
    case True{}:
      +hs = V.among(ds, rs)
      imported_brought(V.doubled(hs, hs), ns, js, mine, rs, hash, pack)
    case False{}:
      {==}

law found_brought:
  for ds: List<&2, L.Name>
  for +ns: List<&2, L.Name>
  for +fs: List<&2, W.Source>
  for +js: List<&2, W.Judged>
  for +hash: String
  for +pack: String
  {Laws.brought(V.found(ds, ns, fs, _u => js), hash, pack,
    Bool.and(L.seen.holds(V.reached(ns, fs, js), pack), V.imports(ns, js, pack, hash))) == True{} : Bool}

def found_brought(ds, ns, fs, js, hash, pack):
  match ds:
    case []:
      {==}
    case +h <> +t:
      made_brought(String.is_empty(P.walk.why(V.walked(ns, fs, js))), h <> t, ns, js, V.own(fs, ns),
        V.reached(ns, fs, js), hash, pack)

def Laws.importers_named(ns, fs, js, hash, pack):
  found_brought(V.doubled(ns, ns), ns, fs, js, hash, pack)

# LAW: and is the project's own when it should be
law own_here:
  for one: Bool
  for +oh: String
  for +hash: String
  for +mine: List<&2, String>
  for +e: {String.eq(oh, hash) == one : Bool}
  {Bool.or(Bool.not(one), Laws.same(L.seen.holds(mine, oh), L.seen.holds(mine, hash))) == True{} : Bool}

def own_here(one, oh, hash, mine, e):
  match one:
    case False{}:
      {==}
    case True{}:
      %Equal.sym(String, oh, hash, Str.string_eq_true(oh, hash, e))
        : {Laws.same(L.seen.holds(mine, _), L.seen.holds(mine, hash)) == True{} : Bool}
      same_self(L.seen.holds(mine, hash))

law imported_own:
  for xs: List<&2, L.Name>
  for +ns: List<&2, L.Name>
  for +js: List<&2, W.Judged>
  for +mine: List<&2, String>
  for +rs: List<&2, String>
  for +hash: String
  {Laws.brought.own(V.imported(xs, ns, js, mine, rs), hash, L.seen.holds(mine, hash)) == True{} : Bool}

def imported_own(xs, ns, js, mine, rs, hash):
  match xs:
    case []:
      {==}
    case L.Name{+on, +oh} <> +t:
      Str.and_true(Bool.or(Bool.not(String.eq(oh, hash)), Laws.same(L.seen.holds(mine, oh), L.seen.holds(mine, hash))),
        Laws.brought.own(V.imported(t, ns, js, mine, rs), hash, L.seen.holds(mine, hash)),
        own_here(String.eq(oh, hash), oh, hash, mine, {==}), imported_own(t, ns, js, mine, rs, hash))

law made_own:
  for read: Bool
  for +ds: List<&2, L.Name>
  for +ns: List<&2, L.Name>
  for +js: List<&2, W.Judged>
  for +mine: List<&2, String>
  for +rs: List<&2, String>
  for +hash: String
  {Laws.brought.own(V.made(read, ds, ns, js, mine, rs), hash, L.seen.holds(mine, hash)) == True{} : Bool}

def made_own(read, ds, ns, js, mine, rs, hash):
  match read:
    case True{}:
      +hs = V.among(ds, rs)
      imported_own(V.doubled(hs, hs), ns, js, mine, rs, hash)
    case False{}:
      {==}

law found_own:
  for ds: List<&2, L.Name>
  for +ns: List<&2, L.Name>
  for +fs: List<&2, W.Source>
  for +js: List<&2, W.Judged>
  for +hash: String
  {Laws.brought.own(V.found(ds, ns, fs, _u => js), hash, L.seen.holds(V.own(fs, ns), hash)) == True{} : Bool}

def found_own(ds, ns, fs, js, hash):
  match ds:
    case []:
      {==}
    case +h <> +t:
      made_own(String.is_empty(P.walk.why(V.walked(ns, fs, js))), h <> t, ns, js, V.own(fs, ns),
        V.reached(ns, fs, js), hash)

def Laws.project_named(ns, fs, js, hash):
  found_own(V.doubled(ns, ns), ns, fs, js, hash)

# ---------------------------------------------------------------------------
# the program

# LAW: a package of a list is among the list's hashes
law has_holds:
  for ps: List<&2, L.Pack>
  for +x: String
  for +e: {L.has(ps, x) == True{} : Bool}
  {L.seen.holds(P.packs.hashes(ps), x) == True{} : Bool}

def has_holds(ps, x, e):
  match ps:
    case []:
      e
    case +p <> +t:
      +h = L.pack.hash(p)
      +rest = L.seen.holds(P.packs.hashes(t), x)
      Walk.any_both(String.eq(x, h), L.has(t, x), L.any.step(String.eq(h, x), _u => rest),
        a => (%Equal.sym(Bool, String.eq(h, x), True{}, same_back(x, h, a))
            : {L.any.step(_, _u => rest) == True{} : Bool}
          {==}),
        b => Walk.any_r(String.eq(h, x), rest, has_holds(t, x, b)), e)

# LAW: and a hash among them is a package of the list
law holds_has:
  for ps: List<&2, L.Pack>
  for +x: String
  for +e: {L.seen.holds(P.packs.hashes(ps), x) == True{} : Bool}
  {L.has(ps, x) == True{} : Bool}

def holds_has(ps, x, e):
  match ps:
    case []:
      e
    case +p <> +t:
      +h = L.pack.hash(p)
      +rest = L.has(t, x)
      Walk.any_both(String.eq(h, x), L.seen.holds(P.packs.hashes(t), x), L.any.step(String.eq(x, h), _u => rest),
        a => (%Equal.sym(Bool, String.eq(x, h), True{}, same_back(h, x, a))
            : {L.any.step(_, _u => rest) == True{} : Bool}
          {==}),
        b => Walk.any_r(String.eq(x, h), rest, holds_has(t, x, b)), e)

# LAW: a walk with nothing to say settled
law read_settled:
  for +wk: P.Walk
  for e: {P.walk.why(wk) == "" : String}
  {Walk.settled(wk) == True{} : Bool}

def read_settled(wk, e):
  Made.why_settled(wk, Equal.cong(String, Bool, s => String.is_empty(s), P.walk.why(wk), "", e))

def Laws.program_holds_own(ns, fs, js, all_read, hash, imports):
  +qu = V.own(fs, ns)
  has_holds(P.walk.packs(V.walked(ns, fs, js)), hash,
    Walk.walk_holds(P.walk.fuel(qu, js), [], ns, js, P.Walk{qu, [], [], ""}, hash,
      read_settled(V.walked(ns, fs, js), all_read), Walk.known_queued(qu, [], [], hash, imports)))

def Laws.program_holds_imports(ns, fs, js, all_read, pack, there, hash, imports):
  +qu = V.own(fs, ns)
  has_holds(P.walk.packs(V.walked(ns, fs, js)), hash,
    Walk.walk_closed(P.walk.fuel(qu, js), [], ns, js, qu, pack, hash, read_settled(V.walked(ns, fs, js), all_read),
      holds_has(P.walk.packs(V.walked(ns, fs, js)), pack, there), imports))

# LAW: a hash of a list whose every hash is in another is in the other
law all_has:
  for xs: List<&2, String>
  for +all: List<&2, String>
  for +x: String
  for +e: {Laws.holds.all(all, xs) == True{} : Bool}
  for +h: {L.seen.holds(xs, x) == True{} : Bool}
  {L.seen.holds(all, x) == True{} : Bool}

def all_has(xs, all, x, e, h):
  match xs:
    case []:
      Eq.bit.absurd(&2, {L.seen.holds(all, x) == True{} : Bool}, h)
    case +y <> +t:
      Walk.any_both(String.eq(y, x), L.seen.holds(t, x), L.seen.holds(all, x),
        a => (%Str.string_eq_true(y, x, a) : {L.seen.holds(all, _) == True{} : Bool}
          Eq.and.left(L.seen.holds(all, y), Laws.holds.all(all, t), e)),
        b => all_has(t, all, x, Eq.and.right(L.seen.holds(all, y), Laws.holds.all(all, t), e), b), h)

# LAW: two lists in another are in it one after the other
law all_append:
  for xs: List<&2, String>
  for +ys: List<&2, String>
  for +all: List<&2, String>
  for +ex: {Laws.holds.all(all, xs) == True{} : Bool}
  for +ey: {Laws.holds.all(all, ys) == True{} : Bool}
  {Laws.holds.all(all, List.append(&2, String, xs, ys)) == True{} : Bool}

def all_append(xs, ys, all, ex, ey):
  match xs:
    case []:
      ey
    case +h <> +t:
      Str.and_true(L.seen.holds(all, h), Laws.holds.all(all, List.append(&2, String, t, ys)),
        Eq.and.left(L.seen.holds(all, h), Laws.holds.all(all, t), ex),
        all_append(t, ys, all, Eq.and.right(L.seen.holds(all, h), Laws.holds.all(all, t), ex), ey))

# LAW: a list that holds what some packages import holds what each of them
# does
law imports_of:
  for ps: List<&2, String>
  for +all: List<&2, String>
  for +ns: List<&2, L.Name>
  for +js: List<&2, W.Judged>
  for +pack: String
  for +e: {Laws.holds.imports(all, ns, js, ps) == True{} : Bool}
  for +h: {L.seen.holds(ps, pack) == True{} : Bool}
  {Laws.holds.all(all, Held.imported(ns, js, pack)) == True{} : Bool}

def imports_of(ps, all, ns, js, pack, e, h):
  match ps:
    case []:
      Eq.bit.absurd(&2, {Laws.holds.all(all, Held.imported(ns, js, pack)) == True{} : Bool}, h)
    case +y <> +t:
      +one = Laws.holds.all(all, Held.imported(ns, js, y))
      +rest = Laws.holds.imports(all, ns, js, t)
      Walk.any_both(String.eq(y, pack), L.seen.holds(t, pack), Laws.holds.all(all, Held.imported(ns, js, pack)),
        a => (%Str.string_eq_true(y, pack, a) : {Laws.holds.all(all, Held.imported(ns, js, _)) == True{} : Bool}
          Eq.and.left(one, rest, e)),
        b => imports_of(t, all, ns, js, pack, Eq.and.right(one, rest, e), b), h)

# whether a walk has queued and resolved nothing outside a list. Proof
# vocabulary.
def inside(+all: List<&2, String>, wk: P.Walk) -> Bool:
  P.Walk{qu, ps, _as, _bad} = wk
  Bool.and(Laws.holds.all(all, qu), Laws.holds.all(all, P.packs.hashes(ps)))

# LAW: a package looked up in a closed list leaves the walk inside it
law look_inside:
  for found: P.Look
  for +all: List<&2, String>
  for +ns: List<&2, L.Name>
  for +js: List<&2, W.Judged>
  for +src: L.Src
  for +h: String
  for +t: List<&2, String>
  for +ps: List<&2, L.Pack>
  for +as: List<&2, String>
  for +bad: String
  for +closed: {Laws.holds.imports(all, ns, js, all) == True{} : Bool}
  for +ef: {P.look(js, h) == found : P.Look}
  for +eh: {L.seen.holds(all, h) == True{} : Bool}
  for +et: {Laws.holds.all(all, t) == True{} : Bool}
  for +ep: {Laws.holds.all(all, P.packs.hashes(ps)) == True{} : Bool}
  {inside(all, P.step.look(found, ns, src, h, t, ps, as, bad)) == True{} : Bool}

def look_inside(found, all, ns, js, src, h, t, ps, as, bad, closed, ef, eh, et, ep):
  match found:
    case P.Absent{}:
      Str.and_true(Laws.holds.all(all, t), Laws.holds.all(all, P.packs.hashes(ps)), et, ep)
    case P.Found{v}:
      match v:
        case W.No{_why}:
          Str.and_true(Laws.holds.all(all, t), Laws.holds.all(all, P.packs.hashes(ps)), et, ep)
        case W.Named{_names}:
          Str.and_true(Laws.holds.all(all, t), Laws.holds.all(all, P.packs.hashes(ps)), et, ep)
        case W.Ok{+files, +ss}:
          +ks = L.kids.in(ns, ss)
          Str.and_true(Laws.holds.all(all, List.append(&2, String, t, ks)),
            Laws.holds.all(all, h <> P.packs.hashes(ps)),
            all_append(t, ks, all, et,
              (%ef : {Laws.holds.all(all, L.kids.in(ns, P.pack.srcs(_))) == True{} : Bool}
              imports_of(all, all, ns, js, h, closed, eh))),
            Str.and_true(L.seen.holds(all, h), Laws.holds.all(all, P.packs.hashes(ps)), eh, ep))

law pick_inside:
  for seen: Bool
  for +all: List<&2, String>
  for +ns: List<&2, L.Name>
  for +js: List<&2, W.Judged>
  for +h: String
  for +t: List<&2, String>
  for +ps: List<&2, L.Pack>
  for +as: List<&2, String>
  for +bad: String
  for +closed: {Laws.holds.imports(all, ns, js, all) == True{} : Bool}
  for +eh: {L.seen.holds(all, h) == True{} : Bool}
  for +et: {Laws.holds.all(all, t) == True{} : Bool}
  for +ep: {Laws.holds.all(all, P.packs.hashes(ps)) == True{} : Bool}
  {inside(all, P.step.pick(seen, [], ns, js, h, P.Walk{t, ps, as, bad})) == True{} : Bool}

def pick_inside(seen, all, ns, js, h, t, ps, as, bad, closed, eh, et, ep):
  match seen:
    case True{}:
      Str.and_true(Laws.holds.all(all, t), Laws.holds.all(all, P.packs.hashes(ps)), et, ep)
    case False{}:
      look_inside(P.look(js, h), all, ns, js, L.origin([], h), h, t, ps, as, bad, closed, {==}, eh, et, ep)

law step_inside:
  for wk: P.Walk
  for +all: List<&2, String>
  for +ns: List<&2, L.Name>
  for +js: List<&2, W.Judged>
  for +closed: {Laws.holds.imports(all, ns, js, all) == True{} : Bool}
  for +e: {inside(all, wk) == True{} : Bool}
  {inside(all, P.walk.step([], ns, js, wk)) == True{} : Bool}

def step_inside(wk, all, ns, js, closed, e):
  match wk:
    case P.Walk{qu, +ps, +as, +bad}:
      match qu:
        case []:
          e
        case +h <> +t:
          +held = Laws.holds.all(all, P.packs.hashes(ps))
          +queued = Eq.and.left(Laws.holds.all(all, h <> t), held, e)
          pick_inside(Bool.or(L.has(ps, h), L.seen.holds(as, h)), all, ns, js, h, t, ps, as, bad, closed,
            Eq.and.left(L.seen.holds(all, h), Laws.holds.all(all, t), queued),
            Eq.and.right(L.seen.holds(all, h), Laws.holds.all(all, t), queued),
            Eq.and.right(Laws.holds.all(all, h <> t), held, e))

law more_inside:
  for done: Bool
  for +all: List<&2, String>
  for +f: Nat
  for +ns: List<&2, L.Name>
  for +js: List<&2, W.Judged>
  for +wk: P.Walk
  for e: {inside(all, wk) == True{} : Bool}
  for ih: {inside(all, P.walk(f, [], ns, js, P.walk.step([], ns, js, wk))) == True{} : Bool}
  {inside(all, P.walk.more(done, wk, now => P.walk(f, [], ns, js, P.walk.step([], ns, js, now)))) == True{} : Bool}

def more_inside(done, _all, _f, _ns, _js, _wk, e, ih):
  match done:
    case True{}:
      e
    case False{}:
      ih

law out_inside:
  for done: Bool
  for wk: P.Walk
  for +all: List<&2, String>
  for e: {inside(all, wk) == True{} : Bool}
  {inside(all, P.walk.out(done, wk)) == True{} : Bool}

def out_inside(done, wk, all, e):
  match done:
    case True{}:
      e
    case False{}:
      match wk:
        case P.Walk{_qu, _ps, _as, _bad}:
          e

# LAW: so does a whole walk
law walk_inside:
  for fuel: Nat
  for +all: List<&2, String>
  for +ns: List<&2, L.Name>
  for +js: List<&2, W.Judged>
  for +wk: P.Walk
  for +closed: {Laws.holds.imports(all, ns, js, all) == True{} : Bool}
  for +e: {inside(all, wk) == True{} : Bool}
  {inside(all, P.walk(fuel, [], ns, js, wk)) == True{} : Bool}

def walk_inside(fuel, all, ns, js, wk, closed, e):
  match fuel:
    case 0n:
      out_inside(P.walk.done(wk), wk, all, e)
    case 1n+f:
      +g = f
      more_inside(P.walk.done(wk), all, g, ns, js, wk, e,
        walk_inside(g, all, ns, js, P.walk.step([], ns, js, wk), closed, step_inside(wk, all, ns, js, closed, e)))

# LAW: and what it resolved is in the list
law inside_has:
  for wk: P.Walk
  for +all: List<&2, String>
  for +x: String
  for e: {inside(all, wk) == True{} : Bool}
  for h: {L.seen.holds(P.packs.hashes(P.walk.packs(wk)), x) == True{} : Bool}
  {L.seen.holds(all, x) == True{} : Bool}

def inside_has(wk, all, x, e, h):
  match wk:
    case P.Walk{+qu, +ps, _as, _bad}:
      all_has(P.packs.hashes(ps), all, x,
        Eq.and.right(Laws.holds.all(all, qu), Laws.holds.all(all, P.packs.hashes(ps)), e), h)

def Laws.program_holds_no_more(ns, fs, js, all, own, closed, hash, there):
  +qu = V.own(fs, ns)
  inside_has(V.walked(ns, fs, js), all, hash,
    walk_inside(P.walk.fuel(qu, js), all, ns, js, P.Walk{qu, [], [], ""}, closed,
      Str.and_true(Laws.holds.all(all, qu), True{}, own, {==})), there)

# ---------------------------------------------------------------------------
# the names that count

# LAW: a name put with the rest leaves the rest there
law know_keeps:
  for name: L.Name
  for +ns: List<&2, L.Name>
  for +nv: String
  for +hash: String
  for +e: {Laws.named(ns, nv, hash) == True{} : Bool}
  {Laws.named(V.know(name, ns), nv, hash) == True{} : Bool}

def know_keeps(name, ns, nv, hash, e):
  match name:
    case L.Name{+on, +oh}:
      +kept = Bool.not(V.is_named(ns, oh))
      keep_shows(kept, on, oh, ns, nv, hash,
        Walk.or_r(Bool.and(kept, Bool.and(String.eq(on, nv), String.eq(oh, hash))), Laws.named(ns, nv, hash), e))

def Laws.lock_names_known(more, ns, nv, hash, locked):
  match more:
    case []:
      locked
    case +h <> t:
      Laws.lock_names_known(t, V.know(h, ns), nv, hash, know_keeps(h, ns, nv, hash, locked))

# LAW: a package with a name keeps one when another name is put or left out
law keep_named:
  for kept: Bool
  for +on: String
  for +oh: String
  for +ns: List<&2, L.Name>
  for +hash: String
  for +e: {V.is_named(ns, hash) == True{} : Bool}
  {V.is_named(V.keep(kept, L.Name{on, oh}, ns), hash) == True{} : Bool}

def keep_named(kept, _on, oh, ns, hash, e):
  match kept:
    case True{}:
      Walk.any_r(String.eq(oh, hash), V.is_named(ns, hash), e)
    case False{}:
      e

law know_named:
  for name: L.Name
  for +ns: List<&2, L.Name>
  for +hash: String
  for +e: {V.is_named(ns, hash) == True{} : Bool}
  {V.is_named(V.know(name, ns), hash) == True{} : Bool}

def know_named(name, ns, hash, e):
  match name:
    case L.Name{+on, +oh}:
      keep_named(Bool.not(V.is_named(ns, oh)), on, oh, ns, hash, e)

# LAW: and through every one put after
law known_named:
  for more: List<&2, L.Name>
  for +ns: List<&2, L.Name>
  for +hash: String
  for +e: {V.is_named(ns, hash) == True{} : Bool}
  {V.is_named(V.known(more, ns), hash) == True{} : Bool}

def known_named(more, ns, hash, e):
  match more:
    case []:
      e
    case +h <> t:
      known_named(t, V.know(h, ns), hash, know_named(h, ns, hash, e))

# LAW: a package whose name is put has one, whether it was there or not
law put_named:
  for has: Bool
  for +on: String
  for +oh: String
  for +ns: List<&2, L.Name>
  for +e: {V.is_named(ns, oh) == has : Bool}
  {V.is_named(V.keep(Bool.not(has), L.Name{on, oh}, ns), oh) == True{} : Bool}

def put_named(has, _on, oh, ns, e):
  match has:
    case True{}:
      e
    case False{}:
      %Equal.sym(Bool, String.eq(oh, oh), True{}, Eq.string_eq_self(oh))
        : {L.any.step(_, _u => V.is_named(ns, oh)) == True{} : Bool}
      {==}

# LAW: a package named ahead of the rest has a name after them all
law first_known:
  for name: L.Name
  for +t: List<&2, L.Name>
  for +ns: List<&2, L.Name>
  for +nv: String
  for +hash: String
  for +e: {Laws.named([name], nv, hash) == True{} : Bool}
  {V.is_named(V.known(t, V.know(name, ns)), hash) == True{} : Bool}

def first_known(name, t, ns, nv, hash, e):
  match name:
    case L.Name{+on, +oh}:
      Walk.or_both(Bool.and(String.eq(on, nv), String.eq(oh, hash)), False{},
        V.is_named(V.known(t, V.know(L.Name{on, oh}, ns)), hash),
        a => (%Str.string_eq_true(oh, hash, Eq.and.right(String.eq(on, nv), String.eq(oh, hash), a))
            : {V.is_named(V.known(t, V.know(L.Name{on, oh}, ns)), _) == True{} : Bool}
          known_named(t, V.know(L.Name{on, oh}, ns), oh, put_named(V.is_named(ns, oh), on, oh, ns, {==}))),
        b => Eq.bit.absurd(&2, {V.is_named(V.known(t, V.know(L.Name{on, oh}, ns)), hash) == True{} : Bool}, b), e)

# LAW: a name of a list is its first or one of the rest
law named_first:
  for name: L.Name
  for +t: List<&2, L.Name>
  for +nv: String
  for +hash: String
  for +e: {Laws.named(name <> t, nv, hash) == True{} : Bool}
  {Bool.or(Laws.named([name], nv, hash), Laws.named(t, nv, hash)) == True{} : Bool}

def named_first(name, t, nv, hash, e):
  match name:
    case L.Name{+on, +oh}:
      +one = Bool.and(String.eq(on, nv), String.eq(oh, hash))
      Walk.or_both(one, Laws.named(t, nv, hash), Bool.or(Bool.or(one, False{}), Laws.named(t, nv, hash)),
        a => Walk.or_l(Bool.or(one, False{}), Laws.named(t, nv, hash), Walk.or_l(one, False{}, a)),
        b => Walk.or_r(Bool.or(one, False{}), Laws.named(t, nv, hash), b), e)

def Laws.ledger_packages_known(more, ns, nv, hash, recorded):
  match more:
    case []:
      Eq.bit.absurd(&2, {V.is_named(ns, hash) == True{} : Bool}, recorded)
    case +h <> +t:
      Walk.or_both(Laws.named([h], nv, hash), Laws.named(t, nv, hash),
        V.is_named(V.known(t, V.know(h, ns)), hash), a => first_known(h, t, ns, nv, hash, a),
        b => Laws.ledger_packages_known(t, V.know(h, ns), nv, hash, b), named_first(h, t, nv, hash, recorded))

# LAW: a name there after one is put was there or is the one
law know_adds:
  for name: L.Name
  for +t: List<&2, L.Name>
  for +ns: List<&2, L.Name>
  for +nv: String
  for +hash: String
  for +e: {Laws.named(V.know(name, ns), nv, hash) == True{} : Bool}
  {Bool.or(Laws.named(name <> t, nv, hash), Laws.named(ns, nv, hash)) == True{} : Bool}

def know_adds(name, t, ns, nv, hash, e):
  match name:
    case L.Name{+on, +oh}:
      +one = Bool.and(String.eq(on, nv), String.eq(oh, hash))
      +kept = Bool.not(V.is_named(ns, oh))
      +here = Bool.or(one, Laws.named(t, nv, hash))
      Walk.or_both(Bool.and(kept, one), Laws.named(ns, nv, hash), Bool.or(here, Laws.named(ns, nv, hash)),
        a => Walk.or_l(here, Laws.named(ns, nv, hash),
          Walk.or_l(one, Laws.named(t, nv, hash), Eq.and.right(kept, one, a))),
        b => Walk.or_r(here, Laws.named(ns, nv, hash), b), keep_shown(kept, on, oh, ns, nv, hash, e))

# LAW: a name in the rest of a list is in the list
law named_rest:
  for name: L.Name
  for +t: List<&2, L.Name>
  for +nv: String
  for +hash: String
  for +e: {Laws.named(t, nv, hash) == True{} : Bool}
  {Laws.named(name <> t, nv, hash) == True{} : Bool}

def named_rest(name, t, nv, hash, e):
  match name:
    case L.Name{+on, +oh}:
      Walk.or_r(Bool.and(String.eq(on, nv), String.eq(oh, hash)), Laws.named(t, nv, hash), e)

def Laws.no_other_names_known(more, ns, nv, hash, counts):
  match more:
    case []:
      counts
    case +h <> +t:
      +goal = Bool.or(Laws.named(h <> t, nv, hash), Laws.named(ns, nv, hash))
      Walk.or_both(Laws.named(t, nv, hash), Laws.named(V.know(h, ns), nv, hash), goal,
        a => Walk.or_l(Laws.named(h <> t, nv, hash), Laws.named(ns, nv, hash), named_rest(h, t, nv, hash, a)),
        b => know_adds(h, t, ns, nv, hash, b), Laws.no_other_names_known(t, V.know(h, ns), nv, hash, counts))

# ---------------------------------------------------------------------------
# when it is said

def Laws.same_lock_quiet(was, path, world, pl, same):
  %Equal.sym(P.Wrote, P.put.plan(pl, path), P.Put{was}, same)
    : {V.noted.wrote(_, was, world) == [] : List<&2, String>}
  %Equal.sym(Bool, String.eq(was, was), True{}, Eq.string_eq_self(was))
    : {V.noted.changed(_, _u => V.told(was, world)) == [] : List<&2, String>}
  {==}

def Laws.no_lock_quiet(was, path, world, pl, kept):
  %Equal.sym(P.Wrote, P.put.plan(pl, path), P.Kept{}, kept)
    : {V.noted.wrote(_, was, world) == [] : List<&2, String>}
  {==}

def Laws.new_lock_said(was, path, world, pl, text, wrote, other, ns, names):
  +led = P.ledger.next(world)
  %names : {V.noted(was, path, world, pl)
    == List.append(&2, String, V.lines(V.movable(V.doubles(V.versions(_, V.files(world), _u => V.judged(world)), led, _,
      V.upgrade.of(world))), V.naming(led, _)), B.lines(B.movable(B.all(V.deps(led))))) : List<&2, String>}
  %Equal.sym(P.Wrote, P.put.plan(pl, path), P.Put{text}, wrote)
    : {V.noted.wrote(_, was, world) == V.told(text, world) : List<&2, String>}
  %Equal.sym(Bool, String.eq(text, was), False{}, other)
    : {V.noted.changed(_, _u => V.told(text, world)) == V.told(text, world) : List<&2, String>}
  {==}

def Laws.doctor_says_all(locked, args, ledger, fs, read, sure, hs, ups, ns, names):
  +led = DW.read.of(ledger)
  %names : {Said.relocked(locked, H.World{args, ledger, fs, read, sure, hs, ups})
    == List.append(&2, String, V.lines(V.doubles(V.versions(_, P.listing.files(fs), _u => H.scan(hs)), led, _, None{}),
      V.naming(led, _)), B.lines(B.all(V.deps(led)))) : List<&2, String>}
  {==}

# ---------------------------------------------------------------------------
# which packages are named

# LAW: a package kept or left out, once it is known whether the project can
# move it
law kept_has:
  for kept: Bool
  for +one: String
  for +vs: List<&2, V.Version>
  for +ways: List<&2, List<&2, V.Step>>
  for +rest: List<&2, V.Double>
  for +name: String
  {Laws.has(V.double.keep(kept, V.Double{one, vs, ways}, rest), name)
    == Bool.or(Bool.and(String.eq(one, name), kept), Laws.has(rest, name)) : Bool}

def kept_has(kept, one, _vs, _ways, rest, name):
  match kept:
    case True{}:
      %Equal.sym(Bool, Bool.and(String.eq(one, name), True{}), String.eq(one, name), and_true(String.eq(one, name)))
        : {Bool.or(String.eq(one, name), Laws.has(rest, name)) == Bool.or(_, Laws.has(rest, name)) : Bool}
      {==}
    case False{}:
      %Equal.sym(Bool, Bool.and(String.eq(one, name), False{}), False{}, and_false(String.eq(one, name)))
        : {Laws.has(rest, name) == Bool.or(_, Laws.has(rest, name)) : Bool}
      {==}

def Laws.lock_names_movable(ds, name):
  match ds:
    case []:
      {==}
    case V.Double{+one, +vs, +ways} <> +t:
      +can = V.is_movable(V.Double{one, vs, ways})
      Equal.trans(Bool, Laws.has(V.double.keep(can, V.Double{one, vs, ways}, V.movable(t)), name),
        Bool.or(Bool.and(String.eq(one, name), can), Laws.has(V.movable(t), name)),
        Bool.or(Bool.and(String.eq(one, name), can), Laws.has.movable(t, name)),
        kept_has(can, one, vs, ways, V.movable(t), name),
        Equal.cong(Bool, Bool, r => Bool.or(Bool.and(String.eq(one, name), can), r), Laws.has(V.movable(t), name),
          Laws.has.movable(t, name), Laws.lock_names_movable(t, name)))

# LAW: a name at the head of a list, or in a rest that agrees
law or_step:
  for one: Bool
  for +left: Bool
  for +right: Bool
  for e: {left == right : Bool}
  {Bool.or(one, left) == L.any.step(one, _u => right) : Bool}

def or_step(one, left, right, e):
  match one:
    case True{}:
      {==}
    case False{}:
      e

# LAW: a first answer goes with either of two that make up the rest
law any_or:
  for one: Bool
  for +rest: Bool
  for +left: Bool
  for +right: Bool
  for e: {rest == Bool.or(left, right) : Bool}
  {L.any.step(one, _u => rest) == Bool.or(L.any.step(one, _u => left), right) : Bool}

def any_or(one, rest, left, right, e):
  match one:
    case True{}:
      {==}
    case False{}:
      e

# LAW: an answer with nothing after it is itself
law step_false:
  for one: Bool
  {L.any.step(one, _u => False{}) == one : Bool}

def step_false(one):
  match one:
    case True{}:
      {==}
    case False{}:
      {==}

# LAW: there is one package for each of these names
law of_has:
  for xs: List<&2, String>
  for +vs: List<&2, V.Version>
  for +led: M.Read
  for +ls: List<&2, L.Name>
  for +upgrade: Maybe<&2, String>
  for +name: String
  {Laws.has(V.doubles.of(xs, vs, led, ls, upgrade), name) == L.seen.holds(xs, name) : Bool}

def of_has(xs, vs, led, ls, upgrade, name):
  match xs:
    case []:
      {==}
    case +h <> +t:
      or_step(String.eq(h, name), Laws.has(V.doubles.of(t, vs, led, ls, upgrade), name), L.seen.holds(t, name),
        of_has(t, vs, led, ls, upgrade, name))

# LAW: names kept once are the names there were, but for ones seen before
law once_step:
  for seen: Bool
  for one: Bool
  for +h: String
  for +t: List<&2, String>
  for +rest: List<&2, String>
  for +before: List<&2, String>
  for +name: String
  for +es: {L.seen.holds(before, h) == seen : Bool}
  for +eo: {String.eq(h, name) == one : Bool}
  for +new: {L.seen.holds(before, name) == False{} : Bool}
  for ih: {L.any.step(one, _u => L.seen.holds(before, name)) == False{} : Bool}
    -> {L.seen.holds(rest, name) == L.seen.holds(t, name) : Bool}
  {L.seen.holds(P.names.once.put(seen, h, rest), name) == L.any.step(one, _u => L.seen.holds(t, name)) : Bool}

def once_step(seen, one, h, t, rest, before, name, es, eo, new, ih):
  match seen one:
    case True{} True{}:
      Eq.bit.absurd2(&2, {L.seen.holds(rest, name) == True{} : Bool},
        Equal.trans(Bool, True{}, L.seen.holds(before, name), False{},
          (%Str.string_eq_true(h, name, eo) : {True{} == L.seen.holds(before, _) : Bool}
          Equal.sym(Bool, L.seen.holds(before, h), True{}, es)), new))
    case True{} False{}:
      ih(new)
    case False{} True{}:
      %Equal.sym(Bool, String.eq(h, name), True{}, eo)
        : {L.any.step(_, _u => L.seen.holds(rest, name)) == True{} : Bool}
      {==}
    case False{} False{}:
      %Equal.sym(Bool, String.eq(h, name), False{}, eo)
        : {L.any.step(_, _u => L.seen.holds(rest, name)) == L.seen.holds(t, name) : Bool}
      ih(new)

law once_has:
  for xs: List<&2, String>
  for +before: List<&2, String>
  for +name: String
  for +new: {L.seen.holds(before, name) == False{} : Bool}
  {L.seen.holds(P.names.once(xs, before), name) == L.seen.holds(xs, name) : Bool}

def once_has(xs, before, name, new):
  match xs:
    case []:
      {==}
    case +h <> +t:
      once_step(L.seen.holds(before, h), String.eq(h, name), h, t, P.names.once(t, h <> before), before, name, {==},
        {==}, new, e => once_has(t, h <> before, name, e))

# LAW: a version's package is named by the version, whatever imports it
law parts_have:
  for vs: List<&2, V.Version>
  for +ms: List<&2, String>
  for +name: String
  {L.seen.holds(V.parts(V.trimmed(vs, ms)), name) == Laws.has.version(vs, name) : Bool}

def parts_have(vs, ms, name):
  match vs:
    case []:
      {==}
    case V.Version{L.Name{+nv, +hash}, +own, +by} <> +t:
      +one = String.eq(Named.hub.part(nv), name)
      Equal.sym(Bool, Bool.or(one, Laws.has.version(t, name)),
        L.any.step(one, _u => L.seen.holds(V.parts(V.trimmed(t, ms)), name)),
        or_step(one, Laws.has.version(t, name), L.seen.holds(V.parts(V.trimmed(t, ms)), name),
          Equal.sym(Bool, L.seen.holds(V.parts(V.trimmed(t, ms)), name), Laws.has.version(t, name),
            parts_have(t, ms, name))))

def Laws.doctor_names_all(vs, led, ns, upgrade, name):
  +ms = V.members(V.deps(led))
  +our = V.trimmed(vs, ms)
  +names = V.parts(our)
  Equal.trans(Bool, Laws.has(V.doubles(vs, led, ns, upgrade), name), L.seen.holds(P.names.once(names, []), name),
    Laws.has.version(vs, name), of_has(P.names.once(names, []), our, led, V.naming(led, ns), upgrade, name),
    Equal.trans(Bool, L.seen.holds(P.names.once(names, []), name), L.seen.holds(names, name),
      Laws.has.version(vs, name), once_has(names, [], name, {==}), parts_have(vs, ms, name)))

# ---------------------------------------------------------------------------
# what the project can move

# LAW: steps in a row hold a command when either part does
law run_append:
  for xs: List<&2, V.Step>
  for +ys: List<&2, V.Step>
  {V.steps.run(List.append(&2, V.Step, xs, ys)) == Bool.or(V.steps.run(xs), V.steps.run(ys)) : Bool}

def run_append(xs, ys):
  match xs:
    case []:
      {==}
    case +h <> +t:
      any_or(Bool.not(String.is_empty(V.step.command(h))), V.steps.run(List.append(&2, V.Step, t, ys)),
        V.steps.run(t), V.steps.run(ys), run_append(t, ys))

# LAW: waiting takes no command
law await_run:
  for names: List<&2, String>
  for want: String
  {V.steps.run(V.await(names, want)) == False{} : Bool}

def await_run(names, want):
  match names:
    case []:
      {==}
    case _h <> _t:
      {==}

# LAW: an upgrade is a command, when it has a name to go by
law put_run:
  for none: Bool
  for name: String
  for want: String
  for +rest: List<&2, V.Step>
  for +some: Bool
  for ih: {V.steps.run(rest) == some : Bool}
  {V.steps.run(V.upgrades.put(none, name, want, rest)) == Bool.or(Bool.not(none), some) : Bool}

def put_run(none, name, want, rest, some, ih):
  match none:
    case True{}:
      ih
    case False{}:
      {==}

# LAW: there is an upgrade to run when a dependency is among the packages
law upgrades_run:
  for hs: List<&2, String>
  for +ds: List<&2, M.Dep>
  for +want: String
  for +upgrade: Maybe<&2, String>
  {V.steps.run(V.upgrades(hs, ds, want, upgrade)) == Laws.some.dependency(hs, ds, upgrade) : Bool}

def upgrades_run(hs, ds, want, upgrade):
  match hs:
    case []:
      {==}
    case +h <> +t:
      +name = V.upgrade.key(ds, h, upgrade)
      put_run(String.is_empty(name), name, want, V.upgrades(t, ds, want, upgrade),
        Laws.some.dependency(t, ds, upgrade), upgrades_run(t, ds, want, upgrade))

# LAW: or something, when the something is nothing
law or_false:
  for b: Bool
  {Bool.or(b, False{}) == b : Bool}

def or_false(b):
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

# LAW: so what the packages behind have to do holds a command then
law packs_run:
  for +hs: List<&2, String>
  for +ds: List<&2, M.Dep>
  for +ls: List<&2, L.Name>
  for +want: String
  for +upgrade: Maybe<&2, String>
  {V.steps.run(V.needs.packs(hs, ds, ls, want, upgrade)) == Laws.some.dependency(hs, ds, upgrade) : Bool}

def packs_run(hs, ds, ls, want, upgrade):
  +ups = V.upgrades(hs, ds, want, upgrade)
  +rest = V.await(V.stuck(hs, ds, ls, upgrade), want)
  +some = Laws.some.dependency(hs, ds, upgrade)
  Equal.trans(Bool, V.steps.run(List.append(&2, V.Step, ups, rest)), Bool.or(V.steps.run(ups), V.steps.run(rest)),
    some, run_append(ups, rest),
    (%Equal.sym(Bool, V.steps.run(rest), False{}, await_run(V.stuck(hs, ds, ls, upgrade), want))
      : {Bool.or(V.steps.run(ups), _) == some : Bool}
    Equal.trans(Bool, Bool.or(V.steps.run(ups), False{}), V.steps.run(ups), some, or_false(V.steps.run(ups)),
      upgrades_run(hs, ds, want, upgrade))))

# LAW: ways in a row hold a command when either part does
law ways_append:
  for xs: List<&2, List<&2, V.Step>>
  for +ys: List<&2, List<&2, V.Step>>
  {V.ways.run(List.append(&2, List<&2, V.Step>, xs, ys)) == Bool.or(V.ways.run(xs), V.ways.run(ys)) : Bool}

def ways_append(xs, ys):
  match xs:
    case []:
      {==}
    case +h <> +t:
      any_or(V.steps.run(h), V.ways.run(List.append(&2, List<&2, V.Step>, t, ys)), V.ways.run(t), V.ways.run(ys),
        ways_append(t, ys))

# LAW: a way put after others holds what it and they do
law put_ways:
  for needs: List<&2, V.Step>
  for +others: List<&2, List<&2, V.Step>>
  {V.ways.run(V.ways.put(needs, others)) == Bool.or(V.ways.run(others), V.steps.run(needs)) : Bool}

def put_ways(needs, others):
  match needs:
    case []:
      Equal.sym(Bool, Bool.or(V.ways.run(others), False{}), V.ways.run(others), or_false(V.ways.run(others)))
    case +h <> +t:
      +one = V.steps.run(h <> t)
      Equal.trans(Bool, V.ways.run(List.append(&2, List<&2, V.Step>, others, [h <> t])),
        Bool.or(V.ways.run(others), V.ways.run([h <> t])), Bool.or(V.ways.run(others), one),
        ways_append(others, [h <> t]),
        Equal.cong(Bool, Bool, b => Bool.or(V.ways.run(others), b), V.ways.run([h <> t]), one, step_false(one)))

# LAW: the project's own step is a command, when there is one
law own_run:
  for none: Bool
  for want: String
  {V.steps.run(Bool.pick(List<&2, V.Step>, none, [], [V.Add{want}])) == Bool.not(none) : Bool}

def own_run(none, want):
  match none:
    case True{}:
      {==}
    case False{}:
      {==}

# LAW: and so is the other way to one version
law turn_run:
  for none: Bool
  for nv: String
  {V.ways.run(Bool.pick(List<&2, List<&2, V.Step>>, none, [], [[V.Add{nv}]])) == Bool.not(none) : Bool}

def turn_run(none, nv):
  match none:
    case True{}:
      {==}
    case False{}:
      {==}

# LAW: what is advised only for a version ez.toml records
law recorded_run:
  for none: Bool
  for +ways: List<&2, List<&2, V.Step>>
  for +can: Bool
  for e: {V.ways.run(ways) == can : Bool}
  {V.ways.run(Bool.pick(List<&2, List<&2, V.Step>>, none, [], ways)) == Bool.and(Bool.not(none), can) : Bool}

def recorded_run(none, ways, can, e):
  match none:
    case True{}:
      {==}
    case False{}:
      e

# LAW: three answers, in another order
law or_turned:
  for a: Bool
  for b: Bool
  for c: Bool
  {Bool.or(a, Bool.or(b, c)) == Bool.or(Bool.or(b, a), c) : Bool}

def or_turned(a, b, c):
  match a b c:
    case True{} True{} True{}:
      {==}
    case True{} True{} False{}:
      {==}
    case True{} False{} True{}:
      {==}
    case True{} False{} False{}:
      {==}
    case False{} True{} True{}:
      {==}
    case False{} True{} False{}:
      {==}
    case False{} False{} True{}:
      {==}
    case False{} False{} False{}:
      {==}

# LAW: a project that imports one version can move by its own step, by the
# other way, or by a dependency's upgrade
law one_run:
  for +one: String
  for +packs: List<&2, V.Step>
  for +turn: String
  for +want: String
  for +dependency: Bool
  for +e: {V.steps.run(packs) == dependency : Bool}
  {V.ways.run(V.ways.put(List.append(&2, V.Step, V.needs.own(one, want), packs), V.turn.way(turn, want)))
    == Bool.or(Bool.or(Bool.not(String.eq(one, want)), Bool.not(Bool.or(String.is_empty(turn), String.eq(turn, want)))),
      dependency) : Bool}

def one_run(one, packs, turn, want, dependency, e):
  +needs = List.append(&2, V.Step, V.needs.own(one, want), packs)
  +other = Bool.not(Bool.or(String.is_empty(turn), String.eq(turn, want)))
  +mine = Bool.not(String.eq(one, want))
  Equal.trans(Bool, V.ways.run(V.ways.put(needs, V.turn.way(turn, want))),
    Bool.or(V.ways.run(V.turn.way(turn, want)), V.steps.run(needs)), Bool.or(Bool.or(mine, other), dependency),
    put_ways(needs, V.turn.way(turn, want)),
    (%Equal.sym(Bool, V.ways.run(V.turn.way(turn, want)), other,
      turn_run(Bool.or(String.is_empty(turn), String.eq(turn, want)), turn))
      : {Bool.or(_, V.steps.run(needs)) == Bool.or(Bool.or(mine, other), dependency) : Bool}
    (%Equal.sym(Bool, V.steps.run(needs), Bool.or(mine, dependency),
      Equal.trans(Bool, V.steps.run(needs), Bool.or(V.steps.run(V.needs.own(one, want)), V.steps.run(packs)),
        Bool.or(mine, dependency), run_append(V.needs.own(one, want), packs),
        (%Equal.sym(Bool, V.steps.run(V.needs.own(one, want)), mine, own_run(String.eq(one, want), want))
          : {Bool.or(_, V.steps.run(packs)) == Bool.or(mine, dependency) : Bool}
        Equal.cong(Bool, Bool, b => Bool.or(mine, b), V.steps.run(packs), dependency, e))))
      : {Bool.or(other, _) == Bool.or(Bool.or(mine, other), dependency) : Bool}
    or_turned(other, mine, dependency))))

# LAW: so the ways there are hold a command exactly when the project can move
law ways_can:
  for mine: List<&2, String>
  for +packs: List<&2, V.Step>
  for +turn: String
  for +want: String
  for +led: M.Read
  for +dependency: Bool
  for +e: {V.steps.run(packs) == dependency : Bool}
  {V.ways.run(V.ways(mine, packs, turn, want, led)) == Laws.can.move(mine, turn, want, dependency, led) : Bool}

def ways_can(mine, packs, turn, want, led, dependency, e):
  match mine:
    case []:
      Equal.trans(Bool, V.ways.run(V.ways.put(packs, [])), V.steps.run(packs), dependency, put_ways(packs, []), e)
    case +one <> more:
      match more:
        case []:
          recorded_run(String.is_empty(L.name.find(L.ledger.names(led), one)),
            V.ways.put(List.append(&2, V.Step, V.needs.own(one, want), packs), V.turn.way(turn, want)),
            Bool.or(Bool.or(Bool.not(String.eq(one, want)),
              Bool.not(Bool.or(String.is_empty(turn), String.eq(turn, want)))), dependency),
            one_run(one, packs, turn, want, dependency, e))
        case _ <> _:
          {==}

# LAW: and there is nothing to run for a package kept at two
law unkept_run:
  for kept: Bool
  for +ways: List<&2, List<&2, V.Step>>
  for +can: Bool
  for e: {V.ways.run(ways) == can : Bool}
  {V.ways.run(V.ways.unkept(kept, _u => ways)) == Bool.and(Bool.not(kept), can) : Bool}

def unkept_run(kept, ways, can, e):
  match kept:
    case True{}:
      {==}
    case False{}:
      e

def Laws.movable_when_a_command_helps(name, vs, led, ls, upgrade):
  +want = V.newest(name, vs)
  +hs = TP.tidy(ls, V.behind(vs, want))
  +packs = V.needs.packs(hs, V.deps(led), ls, want, upgrade)
  +some = Laws.some.dependency(hs, V.deps(led), upgrade)
  unkept_run(V.is_kept(L.ledger.names(led), name), V.ways(V.own.nvs(vs), packs, V.turn(vs), want, led),
    Laws.can.move(V.own.nvs(vs), V.turn(vs), want, some, led),
    ways_can(V.own.nvs(vs), packs, V.turn(vs), want, led, some, packs_run(hs, V.deps(led), ls, want, upgrade)))

# LAW: two strings that differ do so either way round
law other_way:
  for same: Bool
  for +a: String
  for +b: String
  for +e: {String.eq(b, a) == same : Bool}
  for +other: {String.eq(a, b) == False{} : Bool}
  {String.eq(b, a) == False{} : Bool}

def other_way(same, a, b, e, other):
  match same:
    case True{}:
      Eq.bit.absurd2(&2, {String.eq(b, a) == False{} : Bool},
        Equal.trans(Bool, True{}, String.eq(a, b), False{},
          (%Str.string_eq_true(b, a, e) : {True{} == String.eq(_, b) : Bool}
          Equal.sym(Bool, String.eq(b, b), True{}, Eq.string_eq_self(b))), other))
    case False{}:
      e

# LAW: a recorded version is another one to a version it is not, of the same
# package
law others_true:
  for ns: List<&2, L.Name>
  for +one: String
  for +nv: String
  for +had: {Laws.recorded(ns, one) == True{} : Bool}
  for +part: {String.eq(Named.hub.part(one), Named.hub.part(nv)) == True{} : Bool}
  for +other: {String.eq(one, nv) == False{} : Bool}
  {V.others(ns, nv) == True{} : Bool}

# LAW: with the first name looked at
law others_step:
  for hit: Bool
  for +h: String
  for +t: List<&2, L.Name>
  for +one: String
  for +nv: String
  for +e: {String.eq(h, one) == hit : Bool}
  for +had: {Bool.or(hit, Laws.recorded(t, one)) == True{} : Bool}
  for +part: {String.eq(Named.hub.part(one), Named.hub.part(nv)) == True{} : Bool}
  for +other: {String.eq(one, nv) == False{} : Bool}
  for later: {Laws.recorded(t, one) == True{} : Bool} -> {V.others(t, nv) == True{} : Bool}
  {L.any.step(Bool.and(String.eq(Named.hub.part(h), Named.hub.part(nv)), Bool.not(String.eq(h, nv))),
    _u => V.others(t, nv)) == True{} : Bool}

# LAW: a first answer does not take away a later yes
law any_later:
  for one: Bool
  for +rest: Bool
  for e: {rest == True{} : Bool}
  {L.any.step(one, _u => rest) == True{} : Bool}

def any_later(one, rest, e):
  match one:
    case True{}:
      {==}
    case False{}:
      e

def others_step(hit, h, t, one, nv, e, had, part, other, later):
  match hit:
    case True{}:
      %Equal.sym(String, h, one, Str.string_eq_true(h, one, e))
        : {L.any.step(Bool.and(String.eq(Named.hub.part(_), Named.hub.part(nv)), Bool.not(String.eq(_, nv))),
          _u => V.others(t, nv)) == True{} : Bool}
      %Equal.sym(Bool, String.eq(Named.hub.part(one), Named.hub.part(nv)), True{}, part)
        : {L.any.step(Bool.and(_, Bool.not(String.eq(one, nv))), _u => V.others(t, nv)) == True{} : Bool}
      %Equal.sym(Bool, String.eq(one, nv), False{}, other)
        : {L.any.step(Bool.not(_), _u => V.others(t, nv)) == True{} : Bool}
      {==}
    case False{}:
      any_later(Bool.and(String.eq(Named.hub.part(h), Named.hub.part(nv)), Bool.not(String.eq(h, nv))),
        V.others(t, nv), later(had))

def others_true(ns, one, nv, had, part, other):
  match ns:
    case []:
      Eq.bit.absurd(&2, {False{} == True{} : Bool}, had)
    case L.Name{+h, _hash} <> +t:
      others_step(String.eq(h, one), h, t, one, nv, {==}, had, part, other,
        in => others_true(t, one, nv, in, part, other))

# LAW: so a package recorded at two versions is kept at two
law kept_true:
  for ns: List<&2, L.Name>
  for +name: String
  for +one: String
  for +two: String
  for +first: {Laws.recorded(ns, one) == True{} : Bool}
  for +second: {Laws.recorded(ns, two) == True{} : Bool}
  for +part1: {String.eq(Named.hub.part(one), name) == True{} : Bool}
  for +part2: {String.eq(Named.hub.part(two), name) == True{} : Bool}
  for +other: {String.eq(one, two) == False{} : Bool}
  {V.is_kept(ns, name) == True{} : Bool}

# LAW: the first name, when it is one of the two and the other comes later
law kept_here:
  for +h: String
  for +t: List<&2, L.Name>
  for +name: String
  for +one: String
  for +two: String
  for +e: {String.eq(h, one) == True{} : Bool}
  for +later: {Laws.recorded(t, two) == True{} : Bool}
  for +part1: {String.eq(Named.hub.part(one), name) == True{} : Bool}
  for +part2: {String.eq(Named.hub.part(two), name) == True{} : Bool}
  for +other: {String.eq(two, one) == False{} : Bool}
  {L.any.step(Bool.and(String.eq(Named.hub.part(h), name), V.others(t, h)), _u => V.is_kept(t, name)) == True{} : Bool}

def kept_here(h, t, name, one, two, e, later, part1, part2, other):
  %Equal.sym(String, h, one, Str.string_eq_true(h, one, e))
    : {L.any.step(Bool.and(String.eq(Named.hub.part(_), name), V.others(t, _)), _u => V.is_kept(t, name)) == True{}
      : Bool}
  %Equal.sym(Bool, String.eq(Named.hub.part(one), name), True{}, part1)
    : {L.any.step(Bool.and(_, V.others(t, one)), _u => V.is_kept(t, name)) == True{} : Bool}
  %Equal.sym(Bool, V.others(t, one), True{}, others_true(t, two, one, later,
    (%Equal.sym(String, Named.hub.part(one), name, Str.string_eq_true(Named.hub.part(one), name, part1))
      : {String.eq(Named.hub.part(two), _) == True{} : Bool}
    part2), other))
    : {L.any.step(_, _u => V.is_kept(t, name)) == True{} : Bool}
  {==}

# LAW: with the first name looked at
law kept_step:
  for hit1: Bool
  for hit2: Bool
  for +h: String
  for +t: List<&2, L.Name>
  for +name: String
  for +one: String
  for +two: String
  for +e1: {String.eq(h, one) == hit1 : Bool}
  for +e2: {String.eq(h, two) == hit2 : Bool}
  for +first: {Bool.or(hit1, Laws.recorded(t, one)) == True{} : Bool}
  for +second: {Bool.or(hit2, Laws.recorded(t, two)) == True{} : Bool}
  for +part1: {String.eq(Named.hub.part(one), name) == True{} : Bool}
  for +part2: {String.eq(Named.hub.part(two), name) == True{} : Bool}
  for +other: {String.eq(one, two) == False{} : Bool}
  for later: {Laws.recorded(t, one) == True{} : Bool} -> {Laws.recorded(t, two) == True{} : Bool}
    -> {V.is_kept(t, name) == True{} : Bool}
  {L.any.step(Bool.and(String.eq(Named.hub.part(h), name), V.others(t, h)), _u => V.is_kept(t, name)) == True{} : Bool}

def kept_step(hit1, hit2, h, t, name, one, two, e1, e2, first, second, part1, part2, other, later):
  match hit1 hit2:
    case True{} True{}:
      Eq.bit.absurd2(&2, {L.any.step(Bool.and(String.eq(Named.hub.part(h), name), V.others(t, h)),
        _u => V.is_kept(t, name)) == True{} : Bool},
        Equal.trans(Bool, True{}, String.eq(one, two), False{},
          (%Str.string_eq_true(h, one, e1) : {True{} == String.eq(_, two) : Bool}
          Equal.sym(Bool, String.eq(h, two), True{}, e2)), other))
    case True{} False{}:
      kept_here(h, t, name, one, two, e1, second, part1, part2, other_way(String.eq(two, one), one, two, {==}, other))
    case False{} True{}:
      kept_here(h, t, name, two, one, e2, first, part2, part1, other)
    case False{} False{}:
      any_later(Bool.and(String.eq(Named.hub.part(h), name), V.others(t, h)), V.is_kept(t, name),
        later(first, second))

def kept_true(ns, name, one, two, first, second, part1, part2, other):
  match ns:
    case []:
      Eq.bit.absurd(&2, {False{} == True{} : Bool}, first)
    case L.Name{+h, _hash} <> +t:
      kept_step(String.eq(h, one), String.eq(h, two), h, t, name, one, two, {==}, {==}, first, second, part1, part2,
        other, a => b => kept_true(t, name, one, two, a, b, part1, part2, other))

def Laws.recorded_twice_left_alone(name, vs, led, ls, upgrade, one, two, first, second, part1, part2, other):
  +kept = V.is_kept(L.ledger.names(led), name)
  +can = Laws.can.move(V.own.nvs(vs), V.turn(vs), V.newest(name, vs),
    Laws.some.dependency(TP.tidy(ls, V.behind(vs, V.newest(name, vs))), V.deps(led), upgrade), led)
  Equal.trans(Bool, V.is_movable(V.double(name, vs, led, ls, upgrade)), Bool.and(Bool.not(kept), can), False{},
    Laws.movable_when_a_command_helps(name, vs, led, ls, upgrade),
    (%Equal.sym(Bool, kept, True{},
      kept_true(L.ledger.names(led), name, one, two, first, second, part1, part2, other))
      : {Bool.and(Bool.not(_), can) == False{} : Bool}
    {==}))

# ---------------------------------------------------------------------------
# it is a note

def Laws.note_writes_nothing(es, ls, path):
  match es:
    case []:
      Put.says_put(ls, [], path)
    case +e <> +t:
      Equal.cong(P.Wrote, P.Wrote, r => P.put.one(e, path, r),
        P.put.in(List.append(&2, P.Effect, t, P.says.of(ls, [])), path), P.put.in(t, path),
        Laws.note_writes_nothing(t, ls, path))

# LAW: a plan with lines said last is its effects, the lines, and its end
law with_is:
  for pl: P.Plan
  for +ls: List<&2, String>
  {V.with(pl, ls) == P.Plan{List.append(&2, P.Effect, P.effects(pl), P.says.of(ls, [])), R.outcome(pl)} : P.Plan}

def with_is(pl, _ls):
  match pl:
    case P.Plan{_es, _outcome}:
      {==}

def Laws.lock_runs_its_plan(held, back, world, pl):
  with_is(U.ran(back, pl, world), Said.lock(held, back, world, U.ran(back, pl, world)))

def Laws.add_runs_its_plan(ws, at, was, pl):
  with_is(pl, Said.add(at, ws, was, pl))

def Laws.remove_runs_its_plan(ws, at, was, pl):
  with_is(pl, Said.remove(at, ws, was, pl))

def Laws.doctor_runs_its_plan(kw, pl):
  with_is(pl, Said.doctor(kw))

# ---------------------------------------------------------------------------
# what it advises

# LAW: no advice is none
law no_advice:
  for +nv: String
  for goal: Bool
  for told: {"" == nv : String}
  for some: {String.is_empty(nv) == False{} : Bool}
  {goal == True{} : Bool}

def no_advice(nv, goal, told, some):
  Eq.bit.absurd2(&2, {goal == True{} : Bool},
    (%Equal.sym(String, "", nv, told) : {String.is_empty(_) == False{} : Bool}
    some))

# LAW: a string is the one it equals
law same_string:
  for +a: String
  for +b: String
  for e: {a == b : String}
  {String.eq(a, b) == True{} : Bool}

def same_string(a, b, e):
  %e : {String.eq(a, _) == True{} : Bool}
  Eq.string_eq_self(a)

# whether each of two versions is this one or the project's alone, as
# `Laws.rest.own` has it. Proof vocabulary.
def pair(+an: String, +bn: String, alone_a: Bool, alone_b: Bool, +nv: String) -> Bool:
  Bool.and(Bool.or(String.eq(an, nv), alone_a), Bool.and(Bool.or(String.eq(bn, nv), alone_b), True{}))

# LAW: two versions, each the one advised or the project's alone
law pair_holds:
  for +an: String
  for +bn: String
  for +alone_a: Bool
  for +alone_b: Bool
  for +nv: String
  for a: {Bool.or(String.eq(an, nv), alone_a) == True{} : Bool}
  for b: {Bool.or(String.eq(bn, nv), alone_b) == True{} : Bool}
  {pair(an, bn, alone_a, alone_b, nv) == True{} : Bool}

def pair_holds(an, bn, alone_a, alone_b, nv, a, b):
  Str.and_true(Bool.or(String.eq(an, nv), alone_a), Bool.and(Bool.or(String.eq(bn, nv), alone_b), True{}), a,
    Str.and_true(Bool.or(String.eq(bn, nv), alone_b), True{}, b, {==}))

# LAW: of two versions, the one advised is the second when the first is the
# project's alone, and the first when the second is
law pair_advice:
  for left: Bool
  for right: Bool
  for none: Bool
  for +an: String
  for +bn: String
  for +alone_a: Bool
  for +alone_b: Bool
  for +own_a: Bool
  for +own_b: Bool
  for +nv: String
  for +ea: {Bool.and(alone_a, Bool.not(own_b)) == left : Bool}
  for +eb: {Bool.and(alone_b, Bool.not(own_a)) == right : Bool}
  for +en: {String.is_empty(Bool.pick(String, left, bn, "")) == none : Bool}
  for +told: {V.turn.or(none, Bool.pick(String, left, bn, ""), Bool.pick(String, right, an, "")) == nv : String}
  for +some: {String.is_empty(nv) == False{} : Bool}
  {pair(an, bn, alone_a, alone_b, nv) == True{} : Bool}

def pair_advice(left, right, none, an, bn, alone_a, alone_b, own_a, own_b, nv, ea, eb, en, told, some):
  match left right none:
    case True{} _ False{}:
      pair_holds(an, bn, alone_a, alone_b, nv,
        Walk.or_r(String.eq(an, nv), alone_a, Eq.and.left(alone_a, Bool.not(own_b), ea)),
        Walk.or_l(String.eq(bn, nv), alone_b, same_string(bn, nv, told)))
    case True{} True{} True{}:
      pair_holds(an, bn, alone_a, alone_b, nv,
        Walk.or_r(String.eq(an, nv), alone_a, Eq.and.left(alone_a, Bool.not(own_b), ea)),
        Walk.or_r(String.eq(bn, nv), alone_b, Eq.and.left(alone_b, Bool.not(own_a), eb)))
    case True{} False{} True{}:
      no_advice(nv, pair(an, bn, alone_a, alone_b, nv),
        told, some)
    case False{} True{} True{}:
      pair_holds(an, bn, alone_a, alone_b, nv, Walk.or_l(String.eq(an, nv), alone_a, same_string(an, nv, told)),
        Walk.or_r(String.eq(bn, nv), alone_b, Eq.and.left(alone_b, Bool.not(own_a), eb)))
    case False{} False{} True{}:
      no_advice(nv, pair(an, bn, alone_a, alone_b, nv),
        told, some)
    case False{} _ False{}:
      Eq.bit.absurd2(&2, {pair(an, bn, alone_a, alone_b, nv) == True{} : Bool}, en)

def Laws.advised_move_leaves_one(vs, nv, told, some):
  match vs:
    case []:
      no_advice(nv, True{}, told, some)
    case +a <> rest:
      match rest:
        case []:
          no_advice(nv, Laws.rest.own([a], nv), told, some)
        case +b <> more:
          match more:
            case []:
              pair_advice(Bool.and(V.is_alone(a), Bool.not(V.is_own(b))),
                Bool.and(V.is_alone(b), Bool.not(V.is_own(a))), String.is_empty(V.turn.to(a, b)), V.nv(a), V.nv(b),
                V.is_alone(a), V.is_alone(b), V.is_own(a), V.is_own(b),
                nv, {==}, {==}, {==}, told, some)
            case +c <> +d:
              no_advice(nv, Laws.rest.own(a <> (b <> (c <> d)), nv), told, some)
