# the trees a lock lays, against the answers it was given
import Base
import ../../src/check/eq.bend as Eq
import ../../src/lock/plan.bend as P
import ../../src/lock/lock.bend as L
import ../../src/lock/world.bend as W
import ../../laws/LockKeepsWhatItFetched.bend as Laws
import ../../laws/defs/FetchedTrees.bend as D1
import ../../laws/defs/LockInputs.bend as D2

# LAW: judging a list of answers is judging each part
law judge_append:
  for +orgs: List<&2, L.Origin>
  for +hub: String
  for xs: List<&2, W.Reply>
  for +ys: List<&2, W.Reply>
  {W.judge(orgs, hub, List.append(&2, W.Reply, xs, ys))
    == List.append(&2, W.Judged, W.judge(orgs, hub, xs), W.judge(orgs, hub, ys)) : List<&2, W.Judged>}

def judge_append(orgs, hub, xs, ys):
  match xs:
    case []:
      {==}
    case W.Reply{+ask, +a} <> t:
      Equal.cong(List<&2, W.Judged>, List<&2, W.Judged>,
        js => W.Judged{W.ask.hash(ask), W.accept(orgs, hub, W.ask.hash(ask), a)} <> js,
        W.judge(orgs, hub, List.append(&2, W.Reply, t, ys)),
        List.append(&2, W.Judged, W.judge(orgs, hub, t), W.judge(orgs, hub, ys)),
        judge_append(orgs, hub, t, ys))

# "if the first, then the second", which every step below keeps
def then(a: Bool, b: Bool) -> Bool:
  Bool.or(Bool.not(a), b)

# LAW: more on the right keeps it
law then.more:
  for a: Bool
  for x: Bool
  for +y: Bool
  for e: {then(a, y) == True{} : Bool}
  {then(a, Bool.or(x, y)) == True{} : Bool}

def then.more(a, x, y, e):
  match a:
    case False{}:
      {==}
    case True{}:
      match x:
        case True{}:
          {==}
        case False{}:
          e

# LAW: and so does the same on both sides
law then.both:
  for x: Bool
  for +y: Bool
  for +z: Bool
  for e: {then(y, z) == True{} : Bool}
  {then(L.any.step(x, _u => y), Bool.or(x, z)) == True{} : Bool}

def then.both(x, _y, _z, e):
  match x:
    case True{}:
      {==}
    case False{}:
      e

# LAW: a tree judged, laid or not, takes no other out
law pick.keeps:
  for a: Bool
  for here: Bool
  for v: W.Verdict
  for +pl: P.Place
  for +h: String
  for +hash: String
  for +rest: List<&2, P.Effect>
  for e: {then(a, Laws.laid(rest, hash)) == True{} : Bool}
  {then(a, Laws.laid(P.lay.pick(here, v, pl, h, rest), hash)) == True{} : Bool}

def pick.keeps(a, here, v, _pl, h, hash, rest, e):
  match here:
    case False{}:
      e
    case True{}:
      match v:
        case W.No{_why}:
          e
        case W.Named{_names}:
          e
        case W.Ok{_fs, _ss}:
          then.more(a, String.eq(h, hash), Laws.laid(rest, hash), e)

# LAW: a tree fetched is laid when it passed
law pick.new:
  for here: Bool
  for v: W.Verdict
  for +pl: P.Place
  for +h: String
  for +hash: String
  for +more: List<&2, String>
  for +rest: List<&2, P.Effect>
  for c: {here == True{} : Bool}
  for e: {then(L.seen.holds(more, hash), Laws.laid(rest, hash)) == True{} : Bool}
  {then(L.seen.holds(List.append(&2, String, Bool.pick(List<&2, String>, D2.passed(v), [h], []), more), hash),
    Laws.laid(P.lay.pick(here, v, pl, h, rest), hash)) == True{} : Bool}

def pick.new(here, v, pl, h, hash, more, rest, c, e):
  match here:
    case False{}:
      Eq.bit.absurd(&2, {then(L.seen.holds(List.append(&2, String,
          Bool.pick(List<&2, String>, D2.passed(v), [h], []), more), hash),
        Laws.laid(P.lay.pick(False{}, v, pl, h, rest), hash)) == True{} : Bool}, c)
    case True{}:
      match v:
        case W.No{_why}:
          e
        case W.Named{_names}:
          e
        case W.Ok{_fs, _ss}:
          then.both(String.eq(h, hash), L.seen.holds(more, hash), Laws.laid(rest, hash), e)

# whether every hash of one list is in another
def among(xs: List<&2, String>, +cs: List<&2, String>) -> Bool:
  match xs:
    case []:
      True{}
    case h <> t:
      +rest = among(t, cs)
      Bool.and(L.seen.holds(cs, h), rest)

# LAW: a longer list holds what the shorter one did
law held.more:
  for here: Bool
  for +y: Bool
  for +rest: Bool
  for +rest2: Bool
  for i: {then(rest, rest2) == True{} : Bool}
  {then(Bool.and(y, rest), Bool.and(L.any.step(here, _u => y), rest2)) == True{} : Bool}

def held.more(here, y, _rest, _rest2, i):
  match here:
    case True{}:
      match y:
        case False{}:
          {==}
        case True{}:
          i
    case False{}:
      match y:
        case False{}:
          {==}
        case True{}:
          i

# LAW: so a list among another is among a longer one
law among.more:
  for xs: List<&2, String>
  for +c: String
  for +cs: List<&2, String>
  {then(among(xs, cs), among(xs, c <> cs)) == True{} : Bool}

def among.more(xs, c, cs):
  match xs:
    case []:
      {==}
    case +h <> +t:
      held.more(String.eq(c, h), L.seen.holds(cs, h), among(t, cs), among(t, c <> cs),
        among.more(t, c, cs))

# LAW: "then", taken
law then.taken:
  for a: Bool
  for +b: Bool
  for e: {a == True{} : Bool}
  for i: {then(a, b) == True{} : Bool}
  {b == True{} : Bool}

def then.taken(a, b, e, i):
  match a:
    case True{}:
      i
    case False{}:
      Eq.bit.absurd(&2, {b == True{} : Bool}, e)

# LAW: every hash of a list is in it
law among.self:
  for xs: List<&2, String>
  {among(xs, xs) == True{} : Bool}

def among.self(xs):
  match xs:
    case []:
      {==}
    case +h <> +t:
      %Equal.sym(Bool, String.eq(h, h), True{}, Eq.string_eq_self(h))
        : {Bool.and(L.any.step(_, _u => L.seen.holds(t, h)), among(t, h <> t)) == True{} : Bool}
      then.taken(among(t, t), among(t, h <> t), among.self(t), among.more(t, h, t))

# LAW: the hashes fetched after an answer are among those from it on
law among.tail:
  for a: W.Answer
  for +h: String
  for +more: List<&2, String>
  for +cs: List<&2, String>
  for sub: {among(List.append(&2, String, P.fetched.one(h, a), more), cs) == True{} : Bool}
  {among(more, cs) == True{} : Bool}

def among.tail(a, h, more, cs, sub):
  match a:
    case W.Miss{_why}:
      sub
    case W.Said{_text}:
      sub
    case W.Locked{_text}:
      sub
    case W.Got{how, _manifest, _ss}:
      match how:
        case W.Lib{}:
          sub
        case W.Clone{_got}:
          Eq.and.right(L.seen.holds(cs, h), among(more, cs), sub)
        case W.Served{held}:
          match held:
            case True{}:
              sub
            case False{}:
              Eq.and.right(L.seen.holds(cs, h), among(more, cs), sub)

# LAW: one answer: the tree it holds is laid when it was fetched and passed,
# and every tree after it is laid as before
law lays.one:
  for a: W.Answer
  for +orgs: List<&2, L.Origin>
  for +hub: String
  for +h: String
  for +hash: String
  for +pl: P.Place
  for +cs: List<&2, String>
  for +had: List<&2, String>
  for +passed: List<&2, String>
  for +rest: List<&2, P.Effect>
  for sub: {among(List.append(&2, String, P.fetched.one(h, a), had), cs) == True{} : Bool}
  for e: {then(L.seen.holds(passed, hash), Laws.laid(rest, hash)) == True{} : Bool}
  {then(L.seen.holds(List.append(&2, String, D1.fresh.one(orgs, hub, h, a), passed), hash),
    Laws.laid(P.lay.pick(L.seen.holds(cs, h), W.accept(orgs, hub, h, a), pl, h, rest), hash))
    == True{} : Bool}

def lays.one(a, orgs, hub, h, hash, pl, cs, had, passed, rest, sub, e):
  match a:
    case W.Miss{+why}:
      pick.keeps(L.seen.holds(passed, hash), L.seen.holds(cs, h), W.accept(orgs, hub, h, W.Miss{why}),
        pl, h, hash, rest, e)
    case W.Said{+text}:
      pick.keeps(L.seen.holds(passed, hash), L.seen.holds(cs, h), W.accept(orgs, hub, h, W.Said{text}),
        pl, h, hash, rest, e)
    case W.Locked{+text}:
      pick.keeps(L.seen.holds(passed, hash), L.seen.holds(cs, h),
        W.accept(orgs, hub, h, W.Locked{text}), pl, h, hash, rest, e)
    case W.Got{how, +manifest, +ss}:
      match how:
        case W.Lib{}:
          pick.keeps(L.seen.holds(passed, hash), L.seen.holds(cs, h),
            W.accept(orgs, hub, h, W.Got{W.Lib{}, manifest, ss}), pl, h, hash, rest, e)
        case W.Clone{+got}:
          pick.new(L.seen.holds(cs, h), W.accept(orgs, hub, h, W.Got{W.Clone{got}, manifest, ss}),
            pl, h, hash, passed, rest, Eq.and.left(L.seen.holds(cs, h), among(had, cs), sub), e)
        case W.Served{held}:
          match held:
            case True{}:
              pick.keeps(L.seen.holds(passed, hash), L.seen.holds(cs, h),
                W.accept(orgs, hub, h, W.Got{W.Served{True{}}, manifest, ss}), pl, h, hash, rest, e)
            case False{}:
              pick.new(L.seen.holds(cs, h), W.accept(orgs, hub, h, W.Got{W.Served{False{}}, manifest, ss}),
                pl, h, hash, passed, rest, Eq.and.left(L.seen.holds(cs, h), among(had, cs), sub), e)

# LAW: every tree fetched that passed is laid, when the hashes to lay hold
# those fetched
law lays.fetched:
  for rs: List<&2, W.Reply>
  for +orgs: List<&2, L.Origin>
  for +hub: String
  for +cs: List<&2, String>
  for +vs: List<&2, String>
  for +hash: String
  for +rest: List<&2, P.Effect>
  for +sub: {among(P.fetched(rs), cs) == True{} : Bool}
  {then(L.seen.holds(D1.fresh.all(orgs, hub, rs), hash),
    Laws.laid(P.lays(cs, vs, W.judge(orgs, hub, rs), rest), hash)) == True{} : Bool}

def lays.fetched(rs, orgs, hub, cs, vs, hash, rest, sub):
  match rs:
    case []:
      {==}
    case W.Reply{+ask, +a} <> +t:
      +h = W.ask.hash(ask)
      lays.one(a, orgs, hub, h, hash, P.place.of(L.seen.holds(vs, h)), cs, P.fetched(t),
        D1.fresh.all(orgs, hub, t), P.lays(cs, vs, W.judge(orgs, hub, t), rest), sub,
        lays.fetched(t, orgs, hub, cs, vs, hash, rest, among.tail(a, h, P.fetched(t), cs, sub)))
