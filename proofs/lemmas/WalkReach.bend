# what a finished package walk holds: every hash it started from, and every
# import of every package it holds, and nothing outside a set closed under
# imports
import Base
import ../../src/check/eq.bend as Eq
import ../../src/check/str.bend as Str
import ../../src/lock/plan.bend as P
import ../../src/lock/lock.bend as L
import ../../src/lock/world.bend as W
import ../../src/pkg/pkg.bend as K
import ../../laws/LockHoldsEveryImport.bend as Held

# ---------------------------------------------------------------------------
# bits

# LAW: an `or` holds when its left does
law or_l:
  for a: Bool
  for b: Bool
  for e: {a == True{} : Bool}
  {Bool.or(a, b) == True{} : Bool}

def or_l(a, b, e):
  match a:
    case True{}:
      {==}
    case False{}:
      Eq.bit.absurd(&2, {b == True{} : Bool}, e)

# LAW: and when its right does
law or_r:
  for a: Bool
  for b: Bool
  for e: {b == True{} : Bool}
  {Bool.or(a, b) == True{} : Bool}

def or_r(a, _b, e):
  match a:
    case True{}:
      {==}
    case False{}:
      e

# LAW: what follows from either side of an `or` follows from it
law or_both:
  for a: Bool
  for b: Bool
  for goal: Bool
  for f: {a == True{} : Bool} -> {goal == True{} : Bool}
  for g: {b == True{} : Bool} -> {goal == True{} : Bool}
  for e: {Bool.or(a, b) == True{} : Bool}
  {goal == True{} : Bool}

def or_both(a, _b, _goal, f, g, e):
  match a:
    case True{}:
      f({==})
    case False{}:
      g(e)

# LAW: a scan that found it further on holds
law any_r:
  for a: Bool
  for b: Bool
  for e: {b == True{} : Bool}
  {L.any.step(a, _u => b) == True{} : Bool}

def any_r(a, _b, e):
  match a:
    case True{}:
      {==}
    case False{}:
      e

# LAW: what follows from a hit, or from the rest of the scan, follows from
# the scan
law any_both:
  for a: Bool
  for b: Bool
  for goal: Bool
  for f: {a == True{} : Bool} -> {goal == True{} : Bool}
  for g: {b == True{} : Bool} -> {goal == True{} : Bool}
  for e: {L.any.step(a, _u => b) == True{} : Bool}
  {goal == True{} : Bool}

def any_both(a, _b, _goal, f, g, e):
  match a:
    case True{}:
      f({==})
    case False{}:
      g(e)

# ---------------------------------------------------------------------------
# lists of hashes

# LAW: a hash is held by a list it heads
law holds_head:
  for +x: String
  for +xs: List<&2, String>
  {L.seen.holds(x <> xs, x) == True{} : Bool}

def holds_head(x, xs):
  %Equal.sym(Bool, String.eq(x, x), True{}, Eq.string_eq_self(x))
    : {L.any.step(_, _u => L.seen.holds(xs, x)) == True{} : Bool}
  {==}

# LAW: a package is held by a list it heads
law has_head:
  for +x: String
  for +ps: List<&2, L.Pack>
  for +p: L.Pack
  for e: {x == L.pack.hash(p) : String}
  {L.has(p <> ps, x) == True{} : Bool}

def has_head(x, ps, p, e):
  %e : {L.any.step(String.eq(x, _), _u => L.has(ps, x)) == True{} : Bool}
  %Equal.sym(Bool, String.eq(x, x), True{}, Eq.string_eq_self(x))
    : {L.any.step(_, _u => L.has(ps, x)) == True{} : Bool}
  {==}

# LAW: a hash of a list is one of the list with more after it
law holds_left:
  for xs: List<&2, String>
  for +ys: List<&2, String>
  for +x: String
  for e: {L.seen.holds(xs, x) == True{} : Bool}
  {L.seen.holds(List.append(&2, String, xs, ys), x) == True{} : Bool}

def holds_left(xs, ys, x, e):
  match xs:
    case []:
      Eq.bit.absurd(&2, {L.seen.holds(ys, x) == True{} : Bool}, e)
    case +h <> +t:
      +rest = L.seen.holds(List.append(&2, String, t, ys), x)
      any_both(String.eq(h, x), L.seen.holds(t, x), L.any.step(String.eq(h, x), _u => rest),
        a => (%Equal.sym(Bool, String.eq(h, x), True{}, a) : {L.any.step(_, _u => rest) == True{} : Bool}
          {==}),
        b => any_r(String.eq(h, x), rest, holds_left(t, ys, x, b)), e)

# LAW: and of the list with more ahead of it
law holds_right:
  for xs: List<&2, String>
  for +ys: List<&2, String>
  for +x: String
  for +e: {L.seen.holds(ys, x) == True{} : Bool}
  {L.seen.holds(List.append(&2, String, xs, ys), x) == True{} : Bool}

def holds_right(xs, ys, x, e):
  match xs:
    case []:
      e
    case +h <> +t:
      any_r(String.eq(h, x), L.seen.holds(List.append(&2, String, t, ys), x), holds_right(t, ys, x, e))

# ---------------------------------------------------------------------------
# a hash a walk knows: queued, resolved, or still to be asked about

# whether a walk's parts know a hash. Proof vocabulary.
def known(qu: List<&2, String>, ps: List<&2, L.Pack>, as: List<&2, String>, +x: String) -> Bool:
  Bool.or(L.seen.holds(qu, x), Bool.or(L.has(ps, x), L.seen.holds(as, x)))

# whether a walk does
def knows(wk: P.Walk, +x: String) -> Bool:
  P.Walk{qu, ps, as, _bad} = wk
  known(qu, ps, as, x)

# the first refusal of a walk
def bad.of(wk: P.Walk) -> String:
  P.Walk{_qu, _ps, _as, bad} = wk
  bad

# the hashes a walk still has to ask about
def asks.of(wk: P.Walk) -> List<&2, String>:
  P.Walk{_qu, _ps, as, _bad} = wk
  as

# LAW: what is queued is known
law known_queued:
  for +qu: List<&2, String>
  for +ps: List<&2, L.Pack>
  for +as: List<&2, String>
  for +x: String
  for e: {L.seen.holds(qu, x) == True{} : Bool}
  {known(qu, ps, as, x) == True{} : Bool}

def known_queued(qu, ps, as, x, e):
  or_l(L.seen.holds(qu, x), Bool.or(L.has(ps, x), L.seen.holds(as, x)), e)

# LAW: and what is resolved
law known_held:
  for +qu: List<&2, String>
  for +ps: List<&2, L.Pack>
  for +as: List<&2, String>
  for +x: String
  for e: {L.has(ps, x) == True{} : Bool}
  {known(qu, ps, as, x) == True{} : Bool}

def known_held(qu, ps, as, x, e):
  or_r(L.seen.holds(qu, x), Bool.or(L.has(ps, x), L.seen.holds(as, x)),
    or_l(L.has(ps, x), L.seen.holds(as, x), e))

# LAW: and what is to be asked about
law known_asked:
  for +qu: List<&2, String>
  for +ps: List<&2, L.Pack>
  for +as: List<&2, String>
  for +x: String
  for e: {L.seen.holds(as, x) == True{} : Bool}
  {known(qu, ps, as, x) == True{} : Bool}

def known_asked(qu, ps, as, x, e):
  or_r(L.seen.holds(qu, x), Bool.or(L.has(ps, x), L.seen.holds(as, x)),
    or_r(L.has(ps, x), L.seen.holds(as, x), e))

# LAW: a hash a walk knows is the first of its queue, or known without it
law pop_split:
  for +h: String
  for +t: List<&2, String>
  for +ps: List<&2, L.Pack>
  for +as: List<&2, String>
  for +x: String
  for e: {known(h <> t, ps, as, x) == True{} : Bool}
  {Bool.or(String.eq(h, x), known(t, ps, as, x)) == True{} : Bool}

def pop_split(h, t, ps, as, x, e):
  +one = String.eq(h, x)
  +rest = known(t, ps, as, x)
  +more = Bool.or(L.has(ps, x), L.seen.holds(as, x))
  or_both(L.seen.holds(h <> t, x), more, Bool.or(one, rest),
    a => any_both(one, L.seen.holds(t, x), Bool.or(one, rest),
      b => or_l(one, rest, b),
      c => or_r(one, rest, known_queued(t, ps, as, x, c)), a),
    d => or_r(one, rest, or_r(L.seen.holds(t, x), more, d)), e)

# LAW: a resolved package more forgets no hash, nor do more hashes queued
law known_more:
  for +t: List<&2, String>
  for +ks: List<&2, String>
  for +p: L.Pack
  for +ps: List<&2, L.Pack>
  for +as: List<&2, String>
  for +x: String
  for e: {known(t, ps, as, x) == True{} : Bool}
  {known(List.append(&2, String, t, ks), p <> ps, as, x) == True{} : Bool}

def known_more(t, ks, p, ps, as, x, e):
  +qu = List.append(&2, String, t, ks)
  +goal = known(qu, p <> ps, as, x)
  or_both(L.seen.holds(t, x), Bool.or(L.has(ps, x), L.seen.holds(as, x)), goal,
    a => known_queued(qu, p <> ps, as, x, holds_left(t, ks, x, a)),
    b => or_both(L.has(ps, x), L.seen.holds(as, x), goal,
      c => known_held(qu, p <> ps, as, x, any_r(String.eq(x, L.pack.hash(p)), L.has(ps, x), c)),
      d => known_asked(qu, p <> ps, as, x, d), b), e)

# LAW: nor does a hash more to ask about
law known_ask:
  for +t: List<&2, String>
  for +ps: List<&2, L.Pack>
  for +h: String
  for +as: List<&2, String>
  for +x: String
  for e: {known(t, ps, as, x) == True{} : Bool}
  {known(t, ps, h <> as, x) == True{} : Bool}

def known_ask(t, ps, h, as, x, e):
  +goal = known(t, ps, h <> as, x)
  or_both(L.seen.holds(t, x), Bool.or(L.has(ps, x), L.seen.holds(as, x)), goal,
    a => known_queued(t, ps, h <> as, x, a),
    b => or_both(L.has(ps, x), L.seen.holds(as, x), goal,
      c => known_held(t, ps, h <> as, x, c),
      d => known_asked(t, ps, h <> as, x, any_r(String.eq(h, x), L.seen.holds(as, x), d)), b), e)

# ---------------------------------------------------------------------------
# one step forgets no hash

# LAW: a walk refused by a package with words has a refusal
law first_said:
  for bad: String
  for +why: String
  for e: {String.is_empty(P.first(bad, why)) == True{} : Bool}
  {String.is_empty(why) == True{} : Bool}

def first_said(bad, why, e):
  match bad:
    case SNil{}:
      e
    case SCon{+c, +cs}:
      Eq.bit.absurd(&2, {String.is_empty(why) == True{} : Bool}, e)

# LAW: and every refusal has words
law refused_said:
  for +what: String
  for why: String
  for goal: Bool
  for e: {String.is_empty(P.refused.why(what, why)) == True{} : Bool}
  {goal == True{} : Bool}

def refused_said(what, why, goal, e):
  match why:
    case SNil{}:
      Eq.bit.absurd(&2, {goal == True{} : Bool}, e)
    case SCon{+c, +cs}:
      Eq.bit.absurd(&2, {goal == True{} : Bool}, e)

# LAW: a package looked up is resolved, asked about, or refuses the walk, and
# what the walk knew it still knows
law look_knows:
  for found: P.Look
  for +ns: List<&2, L.Name>
  for +src: L.Src
  for +h: String
  for +t: List<&2, String>
  for +ps: List<&2, L.Pack>
  for +as: List<&2, String>
  for +bad: String
  for +x: String
  for +fine: {String.is_empty(bad.of(P.step.look(found, ns, src, h, t, ps, as, bad))) == True{} : Bool}
  for e: {Bool.or(String.eq(h, x), known(t, ps, as, x)) == True{} : Bool}
  {knows(P.step.look(found, ns, src, h, t, ps, as, bad), x) == True{} : Bool}

def look_knows(found, ns, src, h, t, ps, as, bad, x, fine, e):
  match found:
    case P.Absent{}:
      +goal = known(t, ps, h <> as, x)
      or_both(String.eq(h, x), known(t, ps, as, x), goal,
        a => known_asked(t, ps, h <> as, x,
          (%Str.string_eq_true(h, x, a) : {L.seen.holds(h <> as, _) == True{} : Bool}
          holds_head(h, as))),
        b => known_ask(t, ps, h, as, x, b), e)
    case P.Found{v}:
      match v:
        case W.No{+why}:
          refused_said(h, why, knows(P.step.verdict(W.No{why}, ns, src, h, t, ps, as, bad), x),
            first_said(bad, P.refused.why(h, why), fine))
        case W.Named{+names}:
          Eq.bit.absurd(&2, {knows(P.step.verdict(W.Named{names}, ns, src, h, t, ps, as, bad), x) == True{} : Bool},
            first_said(bad, "ez: " ++ h ++ " is imported as a package, and it is not one", fine))
        case W.Ok{+fs, +ss}:
          +ks = L.kids.in(ns, ss)
          +p : L.Pack = L.Pack{h, src, fs}
          +goal = known(List.append(&2, String, t, ks), p <> ps, as, x)
          or_both(String.eq(h, x), known(t, ps, as, x), goal,
            a => known_held(List.append(&2, String, t, ks), p <> ps, as, x,
              (%Str.string_eq_true(h, x, a) : {L.has(p <> ps, _) == True{} : Bool}
              has_head(h, ps, p, {==}))),
            b => known_more(t, ks, p, ps, as, x, b), e)

# LAW: a hash passed over is one the walk knew
law pick_knows:
  for seen: Bool
  for +orgs: List<&2, L.Origin>
  for +ns: List<&2, L.Name>
  for +js: List<&2, W.Judged>
  for +h: String
  for +t: List<&2, String>
  for +ps: List<&2, L.Pack>
  for +as: List<&2, String>
  for +bad: String
  for +x: String
  for +hs: {Bool.or(L.has(ps, h), L.seen.holds(as, h)) == seen : Bool}
  for +fine: {String.is_empty(bad.of(P.step.pick(seen, orgs, ns, js, h, P.Walk{t, ps, as, bad}))) == True{} : Bool}
  for e: {Bool.or(String.eq(h, x), known(t, ps, as, x)) == True{} : Bool}
  {knows(P.step.pick(seen, orgs, ns, js, h, P.Walk{t, ps, as, bad}), x) == True{} : Bool}

def pick_knows(seen, orgs, ns, js, h, t, ps, as, bad, x, hs, fine, e):
  match seen:
    case False{}:
      look_knows(P.look(js, h), ns, L.origin(orgs, h), h, t, ps, as, bad, x, fine, e)
    case True{}:
      or_both(String.eq(h, x), known(t, ps, as, x), known(t, ps, as, x),
        a => (%Str.string_eq_true(h, x, a) : {known(t, ps, as, _) == True{} : Bool}
          or_r(L.seen.holds(t, h), Bool.or(L.has(ps, h), L.seen.holds(as, h)), hs)),
        b => b, e)

# LAW: one step of a walk that is not refused by it forgets no hash
law step_knows:
  for +orgs: List<&2, L.Origin>
  for +ns: List<&2, L.Name>
  for +js: List<&2, W.Judged>
  for wk: P.Walk
  for +x: String
  for +fine: {String.is_empty(bad.of(P.walk.step(orgs, ns, js, wk))) == True{} : Bool}
  for +e: {knows(wk, x) == True{} : Bool}
  {knows(P.walk.step(orgs, ns, js, wk), x) == True{} : Bool}

def step_knows(orgs, ns, js, wk, x, fine, e):
  match wk:
    case P.Walk{qu, +ps, +as, +bad}:
      match qu:
        case []:
          e
        case +h <> +t:
          pick_knows(Bool.or(L.has(ps, h), L.seen.holds(as, h)), orgs, ns, js, h, t, ps, as, bad, x, {==},
            fine, pop_split(h, t, ps, as, x, e))

# ---------------------------------------------------------------------------
# a refusal stays

# LAW: the first refusal is the walk's own when it had one
law first_clean:
  for bad: String
  for +why: String
  for e: {String.is_empty(P.first(bad, why)) == True{} : Bool}
  {String.is_empty(bad) == True{} : Bool}

def first_clean(bad, why, e):
  match bad:
    case SNil{}:
      {==}
    case SCon{+c, +cs}:
      e

# LAW: so a package looked up in a refused walk leaves it refused
law look_clean:
  for found: P.Look
  for +ns: List<&2, L.Name>
  for +src: L.Src
  for +h: String
  for +t: List<&2, String>
  for +ps: List<&2, L.Pack>
  for +as: List<&2, String>
  for +bad: String
  for e: {String.is_empty(bad.of(P.step.look(found, ns, src, h, t, ps, as, bad))) == True{} : Bool}
  {String.is_empty(bad) == True{} : Bool}

def look_clean(found, _ns, _src, h, _t, _ps, _as, bad, e):
  match found:
    case P.Absent{}:
      e
    case P.Found{v}:
      match v:
        case W.No{+why}:
          first_clean(bad, P.refused.why(h, why), e)
        case W.Named{_names}:
          first_clean(bad, "ez: " ++ h ++ " is imported as a package, and it is not one", e)
        case W.Ok{_fs, _ss}:
          e

law pick_clean:
  for seen: Bool
  for +orgs: List<&2, L.Origin>
  for +ns: List<&2, L.Name>
  for +js: List<&2, W.Judged>
  for +h: String
  for +t: List<&2, String>
  for +ps: List<&2, L.Pack>
  for +as: List<&2, String>
  for +bad: String
  for e: {String.is_empty(bad.of(P.step.pick(seen, orgs, ns, js, h, P.Walk{t, ps, as, bad}))) == True{} : Bool}
  {String.is_empty(bad) == True{} : Bool}

def pick_clean(seen, orgs, ns, js, h, t, ps, as, bad, e):
  match seen:
    case True{}:
      e
    case False{}:
      look_clean(P.look(js, h), ns, L.origin(orgs, h), h, t, ps, as, bad, e)

# LAW: and so does a step
law step_clean:
  for +orgs: List<&2, L.Origin>
  for +ns: List<&2, L.Name>
  for +js: List<&2, W.Judged>
  for wk: P.Walk
  for e: {String.is_empty(bad.of(P.walk.step(orgs, ns, js, wk))) == True{} : Bool}
  {String.is_empty(bad.of(wk)) == True{} : Bool}

def step_clean(orgs, ns, js, wk, e):
  match wk:
    case P.Walk{qu, +ps, +as, +bad}:
      match qu:
        case []:
          e
        case +h <> +t:
          pick_clean(Bool.or(L.has(ps, h), L.seen.holds(as, h)), orgs, ns, js, h, t, ps, as, bad, e)

# LAW: a walk that ends with no refusal had none before
law walk_clean:
  for fuel: Nat
  for +orgs: List<&2, L.Origin>
  for +ns: List<&2, L.Name>
  for +js: List<&2, W.Judged>
  for +wk: P.Walk
  for +e: {String.is_empty(bad.of(P.walk(fuel, orgs, ns, js, wk))) == True{} : Bool}
  {String.is_empty(bad.of(wk)) == True{} : Bool}

# LAW: with whether its queue was empty decided
law walk_clean.go:
  for done: Bool
  for +f: Nat
  for +orgs: List<&2, L.Origin>
  for +ns: List<&2, L.Name>
  for +js: List<&2, W.Judged>
  for +wk: P.Walk
  for ih: {String.is_empty(bad.of(P.walk(f, orgs, ns, js, P.walk.step(orgs, ns, js, wk)))) == True{} : Bool}
    -> {String.is_empty(bad.of(P.walk.step(orgs, ns, js, wk))) == True{} : Bool}
  for e: {String.is_empty(bad.of(P.walk.more(done, wk,
    now => P.walk(f, orgs, ns, js, P.walk.step(orgs, ns, js, now))))) == True{} : Bool}
  {String.is_empty(bad.of(wk)) == True{} : Bool}

def walk_clean.go(done, _f, orgs, ns, js, wk, ih, e):
  match done:
    case True{}:
      e
    case False{}:
      step_clean(orgs, ns, js, wk, ih(e))

# LAW: a walk out of fuel, so
law out_clean:
  for done: Bool
  for wk: P.Walk
  for e: {String.is_empty(bad.of(P.walk.out(done, wk))) == True{} : Bool}
  {String.is_empty(bad.of(wk)) == True{} : Bool}

def out_clean(done, wk, e):
  match done:
    case True{}:
      e
    case False{}:
      match wk:
        case P.Walk{_qu, _ps, _as, +bad}:
          first_clean(bad, "ez: the import graph is too deep to lock", e)

def walk_clean(fuel, orgs, ns, js, wk, e):
  match fuel:
    case 0n:
      out_clean(P.walk.done(wk), wk, e)
    case 1n+f:
      +g = f
      walk_clean.go(P.walk.done(wk), g, orgs, ns, js, wk,
        x => walk_clean(g, orgs, ns, js, P.walk.step(orgs, ns, js, wk), x), e)

# ---------------------------------------------------------------------------
# a finished walk

# the queue of a walk
def queue.of(wk: P.Walk) -> List<&2, String>:
  P.Walk{qu, _ps, _as, _bad} = wk
  qu

# LAW: a walk that ends with no refusal still knows every hash it knew
law walk_knows:
  for fuel: Nat
  for +orgs: List<&2, L.Origin>
  for +ns: List<&2, L.Name>
  for +js: List<&2, W.Judged>
  for +wk: P.Walk
  for +x: String
  for +fine: {String.is_empty(bad.of(P.walk(fuel, orgs, ns, js, wk))) == True{} : Bool}
  for +e: {knows(wk, x) == True{} : Bool}
  {knows(P.walk(fuel, orgs, ns, js, wk), x) == True{} : Bool}

# LAW: with whether its queue was empty decided
law walk_knows.go:
  for done: Bool
  for +f: Nat
  for +orgs: List<&2, L.Origin>
  for +ns: List<&2, L.Name>
  for +js: List<&2, W.Judged>
  for +wk: P.Walk
  for +x: String
  for ih: {String.is_empty(bad.of(P.walk(f, orgs, ns, js, P.walk.step(orgs, ns, js, wk)))) == True{} : Bool}
    -> {knows(P.walk.step(orgs, ns, js, wk), x) == True{} : Bool}
    -> {knows(P.walk(f, orgs, ns, js, P.walk.step(orgs, ns, js, wk)), x) == True{} : Bool}
  for +fine: {String.is_empty(bad.of(P.walk.more(done, wk,
    now => P.walk(f, orgs, ns, js, P.walk.step(orgs, ns, js, now))))) == True{} : Bool}
  for +e: {knows(wk, x) == True{} : Bool}
  {knows(P.walk.more(done, wk, now => P.walk(f, orgs, ns, js, P.walk.step(orgs, ns, js, now))), x)
    == True{} : Bool}

def walk_knows.go(done, f, orgs, ns, js, wk, x, ih, fine, e):
  match done:
    case True{}:
      e
    case False{}:
      ih(fine, step_knows(orgs, ns, js, wk, x, walk_clean(f, orgs, ns, js, P.walk.step(orgs, ns, js, wk), fine), e))

# LAW: and one out of fuel knows what it did
law out_knows:
  for done: Bool
  for wk: P.Walk
  for +x: String
  for e: {knows(wk, x) == True{} : Bool}
  {knows(P.walk.out(done, wk), x) == True{} : Bool}

def out_knows(done, wk, x, e):
  match done:
    case True{}:
      e
    case False{}:
      match wk:
        case P.Walk{_qu, _ps, _as, _bad}:
          e

def walk_knows(fuel, orgs, ns, js, wk, x, fine, e):
  match fuel:
    case 0n:
      out_knows(P.walk.done(wk), wk, x, e)
    case 1n+f:
      +g = f
      walk_knows.go(P.walk.done(wk), g, orgs, ns, js, wk, x,
        a => b => walk_knows(g, orgs, ns, js, P.walk.step(orgs, ns, js, wk), x, a, b), fine, e)

# LAW: a walk that ends with no refusal ends with nothing queued
law walk_ends:
  for fuel: Nat
  for +orgs: List<&2, L.Origin>
  for +ns: List<&2, L.Name>
  for +js: List<&2, W.Judged>
  for +wk: P.Walk
  for +fine: {String.is_empty(bad.of(P.walk(fuel, orgs, ns, js, wk))) == True{} : Bool}
  {P.walk.done(P.walk(fuel, orgs, ns, js, wk)) == True{} : Bool}

law walk_ends.go:
  for done: Bool
  for +f: Nat
  for +orgs: List<&2, L.Origin>
  for +ns: List<&2, L.Name>
  for +js: List<&2, W.Judged>
  for +wk: P.Walk
  for ed: {P.walk.done(wk) == done : Bool}
  for ih: {String.is_empty(bad.of(P.walk(f, orgs, ns, js, P.walk.step(orgs, ns, js, wk)))) == True{} : Bool}
    -> {P.walk.done(P.walk(f, orgs, ns, js, P.walk.step(orgs, ns, js, wk))) == True{} : Bool}
  for +fine: {String.is_empty(bad.of(P.walk.more(done, wk,
    now => P.walk(f, orgs, ns, js, P.walk.step(orgs, ns, js, now))))) == True{} : Bool}
  {P.walk.done(P.walk.more(done, wk, now => P.walk(f, orgs, ns, js, P.walk.step(orgs, ns, js, now))))
    == True{} : Bool}

def walk_ends.go(done, _f, _orgs, _ns, _js, _wk, ed, ih, fine):
  match done:
    case True{}:
      ed
    case False{}:
      ih(fine)

law out_ends:
  for done: Bool
  for wk: P.Walk
  for ed: {P.walk.done(wk) == done : Bool}
  for fine: {String.is_empty(bad.of(P.walk.out(done, wk))) == True{} : Bool}
  {P.walk.done(P.walk.out(done, wk)) == True{} : Bool}

def out_ends(done, wk, ed, fine):
  match done:
    case True{}:
      ed
    case False{}:
      match wk:
        case P.Walk{+qu, _ps, _as, +bad}:
          Eq.bit.absurd(&2, {List.is_empty(&2, String, qu) == True{} : Bool},
            first_said(bad, "ez: the import graph is too deep to lock", fine))

def walk_ends(fuel, orgs, ns, js, wk, fine):
  match fuel:
    case 0n:
      out_ends(P.walk.done(wk), wk, {==}, fine)
    case 1n+f:
      +g = f
      walk_ends.go(P.walk.done(wk), g, orgs, ns, js, wk, {==},
        a => walk_ends(g, orgs, ns, js, P.walk.step(orgs, ns, js, wk), a), fine)

# whether a walk ended with nothing refused and nothing left to ask
def settled(wk: P.Walk) -> Bool:
  P.Walk{_qu, _ps, as, bad} = wk
  Bool.and(String.is_empty(bad), List.is_empty(&2, String, as))

# LAW: a hash a walk with nothing queued and nothing to ask knows is resolved
law done_holds:
  for wk: P.Walk
  for +x: String
  for ed: {P.walk.done(wk) == True{} : Bool}
  for es: {settled(wk) == True{} : Bool}
  for e: {knows(wk, x) == True{} : Bool}
  {L.has(P.walk.packs(wk), x) == True{} : Bool}

def done_holds(wk, x, ed, es, e):
  match wk:
    case P.Walk{qu, +ps, as, +bad}:
      match qu as:
        case Con{+q, +qs} _:
          Eq.bit.absurd(&2, {L.has(ps, x) == True{} : Bool}, ed)
        case Nil{} Con{+a, +t}:
          Eq.bit.absurd(&2, {L.has(ps, x) == True{} : Bool},
            Eq.and.right(String.is_empty(bad), False{}, es))
        case Nil{} Nil{}:
          or_both(L.has(ps, x), False{}, L.has(ps, x), a => a,
            b => Eq.bit.absurd(&2, {L.has(ps, x) == True{} : Bool}, b), e)

# LAW: a settled walk has no refusal
law settled_clean:
  for wk: P.Walk
  for e: {settled(wk) == True{} : Bool}
  {String.is_empty(bad.of(wk)) == True{} : Bool}

def settled_clean(wk, e):
  match wk:
    case P.Walk{_qu, _ps, +as, +bad}:
      Eq.and.left(String.is_empty(bad), List.is_empty(&2, String, as), e)

# LAW: so a walk that settles holds every hash it knew at any point before
law walk_holds:
  for +fuel: Nat
  for +orgs: List<&2, L.Origin>
  for +ns: List<&2, L.Name>
  for +js: List<&2, W.Judged>
  for +wk: P.Walk
  for +x: String
  for +es: {settled(P.walk(fuel, orgs, ns, js, wk)) == True{} : Bool}
  for +e: {knows(wk, x) == True{} : Bool}
  {L.has(P.walk.packs(P.walk(fuel, orgs, ns, js, wk)), x) == True{} : Bool}

def walk_holds(fuel, orgs, ns, js, wk, x, es, e):
  +end = P.walk(fuel, orgs, ns, js, wk)
  +fine = settled_clean(end, es)
  done_holds(end, x, walk_ends(fuel, orgs, ns, js, wk, fine), es,
    walk_knows(fuel, orgs, ns, js, wk, x, fine, e))

# ---------------------------------------------------------------------------
# a finished walk is closed under imports

# whether a walk that resolved one package knows one hash. Proof vocabulary.
def follows(wk: P.Walk, +p: String, +x: String) -> Bool:
  P.Walk{qu, +ps, as, _bad} = wk
  Bool.or(Bool.not(L.has(ps, p)), known(qu, ps, as, x))

# LAW: a package just resolved queues what it imports, and one that is not
# resolved asks for nothing
law put_follows:
  for b: Bool
  for +ns: List<&2, L.Name>
  for +js: List<&2, W.Judged>
  for +src: L.Src
  for +h: String
  for +t: List<&2, String>
  for +fs: List<&2, K.Item>
  for +ss: List<&2, String>
  for +ps: List<&2, L.Pack>
  for +as: List<&2, String>
  for +bad: String
  for +p: String
  for +x: String
  for +eb: {String.eq(p, h) == b : Bool}
  for +ef: {P.look(js, h) == P.Found{W.Ok{fs, ss}} : P.Look}
  for +k: {L.seen.holds(Held.imported(ns, js, p), x) == True{} : Bool}
  for a: {Bool.not(L.has(ps, p)) == True{} : Bool}
  {follows(P.Walk{List.append(&2, String, t, L.kids.in(ns, ss)), L.Pack{h, src, fs} <> ps, as, bad}, p, x)
    == True{} : Bool}

def put_follows(b, ns, js, src, h, t, fs, ss, ps, as, bad, p, x, eb, ef, k, a):
  match b:
    case True{}:
      or_r(Bool.not(L.has(L.Pack{h, src, fs} <> ps, p)),
        known(List.append(&2, String, t, L.kids.in(ns, ss)), L.Pack{h, src, fs} <> ps, as, x),
        known_queued(List.append(&2, String, t, L.kids.in(ns, ss)), L.Pack{h, src, fs} <> ps, as, x,
          holds_right(t, L.kids.in(ns, ss), x,
            (%ef : {L.seen.holds(L.kids.in(ns, P.pack.srcs(_)), x) == True{} : Bool}
            %Str.string_eq_true(p, h, eb) : {L.seen.holds(Held.imported(ns, js, _), x) == True{} : Bool}
            k))))
    case False{}:
      or_l(Bool.not(L.has(L.Pack{h, src, fs} <> ps, p)),
        known(List.append(&2, String, t, L.kids.in(ns, ss)), L.Pack{h, src, fs} <> ps, as, x),
        (%Equal.sym(Bool, String.eq(p, h), False{}, eb)
          : {Bool.not(L.any.step(_, _u => L.has(ps, p))) == True{} : Bool}
        a))

# LAW: so a step keeps the imports of a package the walk had not resolved
law look_follows:
  for found: P.Look
  for +ns: List<&2, L.Name>
  for +js: List<&2, W.Judged>
  for +src: L.Src
  for +h: String
  for +t: List<&2, String>
  for +ps: List<&2, L.Pack>
  for +as: List<&2, String>
  for +bad: String
  for +p: String
  for +x: String
  for +ef: {P.look(js, h) == found : P.Look}
  for +k: {L.seen.holds(Held.imported(ns, js, p), x) == True{} : Bool}
  for a: {Bool.not(L.has(ps, p)) == True{} : Bool}
  {follows(P.step.look(found, ns, src, h, t, ps, as, bad), p, x) == True{} : Bool}

def look_follows(found, ns, js, src, h, t, ps, as, bad, p, x, ef, k, a):
  match found:
    case P.Absent{}:
      or_l(Bool.not(L.has(ps, p)), known(t, ps, h <> as, x), a)
    case P.Found{v}:
      match v:
        case W.No{_why}:
          or_l(Bool.not(L.has(ps, p)), known(t, ps, as, x), a)
        case W.Named{_names}:
          or_l(Bool.not(L.has(ps, p)), known(t, ps, as, x), a)
        case W.Ok{+fs, +ss}:
          put_follows(String.eq(p, h), ns, js, src, h, t, fs, ss, ps, as, bad, p, x, {==}, ef, k, a)

law pick_follows:
  for seen: Bool
  for +orgs: List<&2, L.Origin>
  for +ns: List<&2, L.Name>
  for +js: List<&2, W.Judged>
  for +h: String
  for +t: List<&2, String>
  for +ps: List<&2, L.Pack>
  for +as: List<&2, String>
  for +bad: String
  for +p: String
  for +x: String
  for +k: {L.seen.holds(Held.imported(ns, js, p), x) == True{} : Bool}
  for a: {Bool.not(L.has(ps, p)) == True{} : Bool}
  {follows(P.step.pick(seen, orgs, ns, js, h, P.Walk{t, ps, as, bad}), p, x) == True{} : Bool}

def pick_follows(seen, orgs, ns, js, h, t, ps, as, bad, p, x, k, a):
  match seen:
    case True{}:
      or_l(Bool.not(L.has(ps, p)), known(t, ps, as, x), a)
    case False{}:
      look_follows(P.look(js, h), ns, js, L.origin(orgs, h), h, t, ps, as, bad, p, x, {==}, k, a)

# LAW: one step keeps every resolved package's imports known
law step_follows:
  for +orgs: List<&2, L.Origin>
  for +ns: List<&2, L.Name>
  for +js: List<&2, W.Judged>
  for wk: P.Walk
  for +p: String
  for +x: String
  for +k: {L.seen.holds(Held.imported(ns, js, p), x) == True{} : Bool}
  for +fine: {String.is_empty(bad.of(P.walk.step(orgs, ns, js, wk))) == True{} : Bool}
  for e: {follows(wk, p, x) == True{} : Bool}
  {follows(P.walk.step(orgs, ns, js, wk), p, x) == True{} : Bool}

# LAW: a walk that knows a hash follows with it, whatever it resolved
law knows_follows:
  for wk: P.Walk
  for +p: String
  for +x: String
  for e: {knows(wk, x) == True{} : Bool}
  {follows(wk, p, x) == True{} : Bool}

def knows_follows(wk, p, x, e):
  match wk:
    case P.Walk{+qu, +ps, +as, _bad}:
      or_r(Bool.not(L.has(ps, p)), known(qu, ps, as, x), e)

def step_follows(orgs, ns, js, wk, p, x, k, fine, e):
  match wk:
    case P.Walk{qu, +ps, +as, +bad}:
      match qu:
        case []:
          e
        case +h <> +t:
          +wh : P.Walk = P.Walk{h <> t, ps, as, bad}
          +now = P.walk.step(orgs, ns, js, wh)
          or_both(Bool.not(L.has(ps, p)), known(h <> t, ps, as, x), follows(now, p, x),
            a => pick_follows(Bool.or(L.has(ps, h), L.seen.holds(as, h)), orgs, ns, js, h, t, ps, as, bad, p, x, k, a),
            b => knows_follows(now, p, x, step_knows(orgs, ns, js, wh, x, fine, b)), e)

# LAW: and so does a walk that ends with no refusal
law walk_follows:
  for fuel: Nat
  for +orgs: List<&2, L.Origin>
  for +ns: List<&2, L.Name>
  for +js: List<&2, W.Judged>
  for +wk: P.Walk
  for +p: String
  for +x: String
  for +k: {L.seen.holds(Held.imported(ns, js, p), x) == True{} : Bool}
  for +fine: {String.is_empty(bad.of(P.walk(fuel, orgs, ns, js, wk))) == True{} : Bool}
  for +e: {follows(wk, p, x) == True{} : Bool}
  {follows(P.walk(fuel, orgs, ns, js, wk), p, x) == True{} : Bool}

law walk_follows.go:
  for done: Bool
  for +f: Nat
  for +orgs: List<&2, L.Origin>
  for +ns: List<&2, L.Name>
  for +js: List<&2, W.Judged>
  for +wk: P.Walk
  for +p: String
  for +x: String
  for +k: {L.seen.holds(Held.imported(ns, js, p), x) == True{} : Bool}
  for ih: {String.is_empty(bad.of(P.walk(f, orgs, ns, js, P.walk.step(orgs, ns, js, wk)))) == True{} : Bool}
    -> {follows(P.walk.step(orgs, ns, js, wk), p, x) == True{} : Bool}
    -> {follows(P.walk(f, orgs, ns, js, P.walk.step(orgs, ns, js, wk)), p, x) == True{} : Bool}
  for +fine: {String.is_empty(bad.of(P.walk.more(done, wk,
    now => P.walk(f, orgs, ns, js, P.walk.step(orgs, ns, js, now))))) == True{} : Bool}
  for +e: {follows(wk, p, x) == True{} : Bool}
  {follows(P.walk.more(done, wk, now => P.walk(f, orgs, ns, js, P.walk.step(orgs, ns, js, now))), p, x)
    == True{} : Bool}

def walk_follows.go(done, f, orgs, ns, js, wk, p, x, k, ih, fine, e):
  match done:
    case True{}:
      e
    case False{}:
      ih(fine, step_follows(orgs, ns, js, wk, p, x, k,
        walk_clean(f, orgs, ns, js, P.walk.step(orgs, ns, js, wk), fine), e))

law out_follows:
  for done: Bool
  for wk: P.Walk
  for +p: String
  for +x: String
  for e: {follows(wk, p, x) == True{} : Bool}
  {follows(P.walk.out(done, wk), p, x) == True{} : Bool}

def out_follows(done, wk, p, x, e):
  match done:
    case True{}:
      e
    case False{}:
      match wk:
        case P.Walk{_qu, _ps, _as, _bad}:
          e

def walk_follows(fuel, orgs, ns, js, wk, p, x, k, fine, e):
  match fuel:
    case 0n:
      out_follows(P.walk.done(wk), wk, p, x, e)
    case 1n+f:
      +g = f
      walk_follows.go(P.walk.done(wk), g, orgs, ns, js, wk, p, x, k,
        a => b => walk_follows(g, orgs, ns, js, P.walk.step(orgs, ns, js, wk), p, x, k, a, b), fine, e)

# LAW: a walk that resolved a package knows what follows from it
law follows_knows:
  for wk: P.Walk
  for +p: String
  for +x: String
  for +h: {L.has(P.walk.packs(wk), p) == True{} : Bool}
  for e: {follows(wk, p, x) == True{} : Bool}
  {knows(wk, x) == True{} : Bool}

def follows_knows(wk, p, x, h, e):
  match wk:
    case P.Walk{+qu, +ps, +as, _bad}:
      or_both(Bool.not(L.has(ps, p)), known(qu, ps, as, x), known(qu, ps, as, x),
        a => Eq.bit.absurd(&2, {known(qu, ps, as, x) == True{} : Bool},
          Equal.trans(Bool, False{}, Bool.not(L.has(ps, p)), True{},
            (%Equal.sym(Bool, L.has(ps, p), True{}, h) : {False{} == Bool.not(_) : Bool}
            {==}), a)),
        b => b, e)

# LAW: so a walk that settles, begun with nothing resolved, holds every
# import of every package it holds
law walk_closed:
  for +fuel: Nat
  for +orgs: List<&2, L.Origin>
  for +ns: List<&2, L.Name>
  for +js: List<&2, W.Judged>
  for +qu: List<&2, String>
  for +p: String
  for +x: String
  for +es: {settled(P.walk(fuel, orgs, ns, js, P.Walk{qu, [], [], ""})) == True{} : Bool}
  for +h: {L.has(P.walk.packs(P.walk(fuel, orgs, ns, js, P.Walk{qu, [], [], ""})), p) == True{} : Bool}
  for +k: {L.seen.holds(Held.imported(ns, js, p), x) == True{} : Bool}
  {L.has(P.walk.packs(P.walk(fuel, orgs, ns, js, P.Walk{qu, [], [], ""})), x) == True{} : Bool}

def walk_closed(fuel, orgs, ns, js, qu, p, x, es, h, k):
  +wk : P.Walk = P.Walk{qu, [], [], ""}
  +end = P.walk(fuel, orgs, ns, js, wk)
  +fine = settled_clean(end, es)
  done_holds(end, x, walk_ends(fuel, orgs, ns, js, wk, fine), es,
    follows_knows(end, p, x, h, walk_follows(fuel, orgs, ns, js, wk, p, x, k, fine, {==})))

# ---------------------------------------------------------------------------
# a walk stays inside a set closed under imports

# whether every hash of a list is a package of another. Proof vocabulary.
def within(+ms: List<&2, L.Pack>, xs: List<&2, String>) -> Bool:
  match xs:
    case []:
      True{}
    case +h <> t:
      +rest = within(ms, t)
      Bool.and(L.has(ms, h), rest)

# whether every package of a list is
def packs.within(+ms: List<&2, L.Pack>, ps: List<&2, L.Pack>) -> Bool:
  match ps:
    case []:
      True{}
    case +h <> t:
      +rest = packs.within(ms, t)
      Bool.and(L.has(ms, L.pack.hash(h)), rest)

# whether a walk has queued and resolved nothing outside a list
def inside(+ms: List<&2, L.Pack>, wk: P.Walk) -> Bool:
  P.Walk{qu, ps, _as, _bad} = wk
  Bool.and(within(ms, qu), packs.within(ms, ps))

# LAW: two lists within a list are, one after the other
law within_append:
  for +ms: List<&2, L.Pack>
  for xs: List<&2, String>
  for +ys: List<&2, String>
  for +ex: {within(ms, xs) == True{} : Bool}
  for +ey: {within(ms, ys) == True{} : Bool}
  {within(ms, List.append(&2, String, xs, ys)) == True{} : Bool}

def within_append(ms, xs, ys, ex, ey):
  match xs:
    case []:
      ey
    case +h <> +t:
      Str.and_true(L.has(ms, h), within(ms, List.append(&2, String, t, ys)),
        Eq.and.left(L.has(ms, h), within(ms, t), ex),
        within_append(ms, t, ys, Eq.and.right(L.has(ms, h), within(ms, t), ex), ey))

# LAW: a package of a list within another is a package of the other
law packs_within_has:
  for +ms: List<&2, L.Pack>
  for ps: List<&2, L.Pack>
  for +x: String
  for +e: {packs.within(ms, ps) == True{} : Bool}
  for h: {L.has(ps, x) == True{} : Bool}
  {L.has(ms, x) == True{} : Bool}

def packs_within_has(ms, ps, x, e, h):
  match ps:
    case []:
      Eq.bit.absurd(&2, {L.has(ms, x) == True{} : Bool}, h)
    case +p <> +t:
      any_both(String.eq(x, L.pack.hash(p)), L.has(t, x), L.has(ms, x),
        a => (%Equal.sym(String, x, L.pack.hash(p), Str.string_eq_true(x, L.pack.hash(p), a))
          : {L.has(ms, _) == True{} : Bool}
          Eq.and.left(L.has(ms, L.pack.hash(p)), packs.within(ms, t), e)),
        b => packs_within_has(ms, t, x, Eq.and.right(L.has(ms, L.pack.hash(p)), packs.within(ms, t), e), b), h)

# whether every hash of a list is one of another list. Proof vocabulary.
def among(+all: List<&2, String>, xs: List<&2, String>) -> Bool:
  match xs:
    case []:
      True{}
    case +h <> t:
      +rest = among(all, t)
      Bool.and(L.seen.holds(all, h), rest)

# LAW: a list among another is among it with one more ahead
law among_more:
  for +a: String
  for +all: List<&2, String>
  for xs: List<&2, String>
  for +e: {among(all, xs) == True{} : Bool}
  {among(a <> all, xs) == True{} : Bool}

def among_more(a, all, xs, e):
  match xs:
    case []:
      {==}
    case +h <> +t:
      Str.and_true(L.seen.holds(a <> all, h), among(a <> all, t),
        any_r(String.eq(a, h), L.seen.holds(all, h), Eq.and.left(L.seen.holds(all, h), among(all, t), e)),
        among_more(a, all, t, Eq.and.right(L.seen.holds(all, h), among(all, t), e)))

# LAW: a list is among itself
law among_self:
  for xs: List<&2, String>
  {among(xs, xs) == True{} : Bool}

def among_self(xs):
  match xs:
    case []:
      {==}
    case +h <> +t:
      Str.and_true(L.seen.holds(h <> t, h), among(h <> t, t), holds_head(h, t),
        among_more(h, t, t, among_self(t)))
