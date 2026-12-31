# what walking a path's components does with a split, a join and a normal form
import Base
import ../../src/check/eq.bend as Eq
import ../../src/check/str.bend as S
import ../../src/pkg/path.bend as P
import ../../laws/defs/PlainNames.bend as D

# ---------------------------------------------------------------------------
# booleans

# a disjunction that is false has a false left side
law or_left:
  for a: Bool
  for b: Bool
  for +e: {Bool.or(a, b) == False{} : Bool}
  {a == False{} : Bool}

def or_left(a, b, e):
  match a:
    case True{}:
      e
    case False{}:
      {==}

# and a false right side
law or_right:
  for a: Bool
  for b: Bool
  for +e: {Bool.or(a, b) == False{} : Bool}
  {b == False{} : Bool}

def or_right(a, b, e):
  match a:
    case True{}:
      Eq.bit.absurd2(&2, {b == False{} : Bool}, e)
    case False{}:
      e

# ---------------------------------------------------------------------------
# splitting and joining

# a component that a join can carry: not empty, and free of separators
def solid(+part: String) -> Bool:
  Bool.and(Bool.not(String.is_empty(part)), S.clear(part, '/'))

# every component of a list, so
def solids(ps: List<&2, String>) -> Bool:
  match ps:
    case []:
      True{}
    case h <> t:
      rest = solids(t)
      Bool.and(solid(h), rest)

# whether a list holds anything
def some(ps: List<&2, String>) -> Bool:
  match ps:
    case []:
      False{}
    case _h <> _t:
      True{}

# a pushed character leaves a list that holds something
law push_some:
  for c: Char
  for ps: List<&2, String>
  {some(String.split.push(c, ps)) == True{} : Bool}

def push_some(c, ps):
  match ps:
    case []:
      {==}
    case _h <> _t:
      {==}

# a split holds something
law split_some:
  for s: String
  {some(String.split(s, '/')) == True{} : Bool}

# once it is known whether the character cuts
law split_some.fin:
  for c: Char
  for r: List<&2, String>
  for cut: Bool
  {some(String.split.fin(c, r, cut)) == True{} : Bool}

def split_some.fin(c, r, cut):
  match cut:
    case True{}:
      {==}
    case False{}:
      push_some(c, r)

def split_some(s):
  match s:
    case SNil{}:
      {==}
    case SCon{+h, t}:
      split_some.fin(h, String.split(t, '/'), Char.is_eq(h, '/'))

# a character pushed onto two lists goes onto the first, when it holds something
law push_append:
  for c: Char
  for xs: List<&2, String>
  for ys: List<&2, String>
  for +e: {some(xs) == True{} : Bool}
  {String.split.push(c, List.append(&2, String, xs, ys))
    == List.append(&2, String, String.split.push(c, xs), ys) : List<&2, String>}

def push_append(c, xs, ys, e):
  match xs:
    case []:
      Eq.bit.absurd(&2, {String.split.push(c, List.append(&2, String, [], ys))
        == List.append(&2, String, String.split.push(c, []), ys) : List<&2, String>}, e)
    case _h <> _t:
      {==}

# the same once it is known whether the character cuts
law fin_append:
  for c: Char
  for xs: List<&2, String>
  for ys: List<&2, String>
  for cut: Bool
  for +e: {some(xs) == True{} : Bool}
  {String.split.fin(c, List.append(&2, String, xs, ys), cut)
    == List.append(&2, String, String.split.fin(c, xs, cut), ys) : List<&2, String>}

def fin_append(c, xs, ys, cut, e):
  match cut:
    case True{}:
      {==}
    case False{}:
      push_append(c, xs, ys, e)

# a path split at a separator is its two halves split
law split_append:
  for a: String
  for +b: String
  {String.split(String.append(a, SCon{'/', b}), '/')
    == List.append(&2, String, String.split(a, '/'), String.split(b, '/')) : List<&2, String>}

def split_append(a, b):
  match a:
    case SNil{}:
      Equal.cong(Bool, List<&2, String>, x => String.split.fin('/', String.split(b, '/'), x),
        Char.is_eq('/', '/'), True{}, Eq.char_eq_self('/'))
    case SCon{+h, +t}:
      Equal.trans(List<&2, String>,
        String.split.fin(h, String.split(String.append(t, SCon{'/', b}), '/'), Char.is_eq(h, '/')),
        String.split.fin(h, List.append(&2, String, String.split(t, '/'), String.split(b, '/')), Char.is_eq(h, '/')),
        List.append(&2, String, String.split.fin(h, String.split(t, '/'), Char.is_eq(h, '/')), String.split(b, '/')),
        Equal.cong(List<&2, String>, List<&2, String>, x => String.split.fin(h, x, Char.is_eq(h, '/')),
          String.split(String.append(t, SCon{'/', b}), '/'),
          List.append(&2, String, String.split(t, '/'), String.split(b, '/')),
          split_append(t, b)),
        fin_append(h, String.split(t, '/'), String.split(b, '/'), Char.is_eq(h, '/'), split_some(t)))

# a component free of separators splits into itself
law split_one:
  for s: String
  for +e: {S.clear(s, '/') == True{} : Bool}
  {String.split(s, '/') == [s] : List<&2, String>}

def split_one(s, e):
  match s:
    case SNil{}:
      {==}
    case SCon{+h, +t}:
      Equal.trans(List<&2, String>,
        String.split.fin(h, String.split(t, '/'), Char.is_eq(h, '/')),
        String.split.fin(h, String.split(t, '/'), False{}),
        [SCon{h, t}],
        Equal.cong(Bool, List<&2, String>, x => String.split.fin(h, String.split(t, '/'), x),
          Char.is_eq(h, '/'), False{},
          Eq.not.true(Char.is_eq(h, '/'), Eq.and.left(Bool.not(Char.is_eq(h, '/')), S.clear(t, '/'), e))),
        Equal.cong(List<&2, String>, List<&2, String>, x => String.split.fin(h, x, False{}),
          String.split(t, '/'), [t],
          split_one(t, Eq.and.right(Bool.not(Char.is_eq(h, '/')), S.clear(t, '/'), e))))

# a join of solid components splits back into them
law split_join:
  for t: List<&2, String>
  for +x: String
  for +e: {solids(x <> t) == True{} : Bool}
  {String.split(String.join.go(t, x, "/"), '/') == x <> t : List<&2, String>}

def split_join(t, x, e):
  match t:
    case []:
      split_one(x, Eq.and.right(Bool.not(String.is_empty(x)), S.clear(x, '/'), Eq.and.left(solid(x), True{}, e)))
    case +y <> +r:
      +hx = Eq.and.left(solid(x), solids(y <> r), e)
      +cx = Eq.and.right(Bool.not(String.is_empty(x)), S.clear(x, '/'), hx)
      Equal.trans(List<&2, String>,
        String.split(String.append(x, SCon{'/', String.join.go(r, y, "/")}), '/'),
        List.append(&2, String, String.split(x, '/'), String.split(String.join.go(r, y, "/"), '/')),
        x <> (y <> r),
        split_append(x, String.join.go(r, y, "/")),
        Equal.trans(List<&2, String>,
          List.append(&2, String, String.split(x, '/'), String.split(String.join.go(r, y, "/"), '/')),
          List.append(&2, String, [x], String.split(String.join.go(r, y, "/"), '/')),
          x <> (y <> r),
          Equal.cong(List<&2, String>, List<&2, String>,
            z => List.append(&2, String, z, String.split(String.join.go(r, y, "/"), '/')),
            String.split(x, '/'), [x], split_one(x, cx)),
          Equal.cong(List<&2, String>, List<&2, String>, z => x <> z,
            String.split(String.join.go(r, y, "/"), '/'), y <> r,
            split_join(r, y, Eq.and.right(solid(x), solids(y <> r), e)))))

# a join of solid components does not begin at the root
law join_relative:
  for xs: List<&2, String>
  for +e: {solids(xs) == True{} : Bool}
  {String.starts_with(String.join(xs, "/"), "/") == False{} : Bool}

# a first character that is no separator does not start the root
law not_root:
  for +h: Char
  for +t: String
  for +e: {Char.is_eq(h, '/') == False{} : Bool}
  {String.starts_with(SCon{h, t}, "/") == False{} : Bool}

def not_root(h, t, e):
  Equal.cong(Bool, Bool, x => String.starts_with.go.if("", t, x), Char.is_eq(h, '/'), False{}, e)

# a join whose first component is solid, once the rest is in hand
law join_relative.head:
  for x: String
  for +r: List<&2, String>
  for +e: {solid(x) == True{} : Bool}
  {String.starts_with(String.join(x <> r, "/"), "/") == False{} : Bool}

# the same once the first component is a character and more
law join_relative.tail:
  for +h: Char
  for +t: String
  for r: List<&2, String>
  for +e: {Char.is_eq(h, '/') == False{} : Bool}
  {String.starts_with(String.join(SCon{h, t} <> r, "/"), "/") == False{} : Bool}

def join_relative.tail(h, t, r, e):
  match r:
    case []:
      not_root(h, t, e)
    case +y <> +q:
      not_root(h, String.append(t, SCon{'/', String.join.go(q, y, "/")}), e)

def join_relative.head(x, r, e):
  match x:
    case SNil{}:
      Eq.bit.absurd(&2, {String.starts_with(String.join(SNil{} <> r, "/"), "/") == False{} : Bool}, e)
    case SCon{+h, +t}:
      join_relative.tail(h, t, r, Eq.not.true(Char.is_eq(h, '/'),
        Eq.and.left(Bool.not(Char.is_eq(h, '/')), S.clear(t, '/'), e)))

def join_relative(xs, e):
  match xs:
    case []:
      {==}
    case +x <> +r:
      join_relative.head(x, r, Eq.and.left(solid(x), solids(r), e))

# ---------------------------------------------------------------------------
# walking components

# walking two lists one after the other is walking them appended
law walk_append:
  for a: List<&2, String>
  for +b: List<&2, String>
  for st: P.Walk
  {P.norm.walk(List.append(&2, String, a, b), st) == P.norm.walk(b, P.norm.walk(a, st)) : P.Walk}

def walk_append(a, b, st):
  match a:
    case []:
      {==}
    case h <> t:
      walk_append(t, b, P.norm.step(st, h))

# what a walk has kept
def outof(st: P.Walk) -> List<&2, String>:
  P.Walk{_abs, out} = st
  out

# one step of a relative walk
def next(out: List<&2, String>, part: String) -> List<&2, String>:
  outof(P.norm.step(P.Walk{False{}, out}, part))

# a relative walk stays one
law step_relative:
  for +out: List<&2, String>
  for k: P.Comp
  {P.norm.go(P.Walk{False{}, out}, k)
    == P.Walk{False{}, outof(P.norm.go(P.Walk{False{}, out}, k))} : P.Walk}

def step_relative(out, k):
  match k:
    case P.CSkip{}:
      {==}
    case P.CUp{}:
      {==}
    case P.CName{_s}:
      {==}

# what a walk is at, told as the state it reaches: the kept components pushed
# back one at a time, the first of them last
def unwind(out: List<&2, String>, st: P.Walk) -> P.Walk:
  match out:
    case []:
      st
    case h <> t:
      P.norm.step(unwind(t, st), h)

# a component a walk keeps: solid, and a climb or a name
def kept(+part: String) -> Bool:
  Bool.and(solid(part), Bool.or(String.eq(part, ".."), D.name(part)))

# every component a walk keeps, so
def kepts(ps: List<&2, String>) -> Bool:
  match ps:
    case []:
      True{}
    case h <> t:
      rest = kepts(t)
      Bool.and(kept(h), rest)

# a name is classified as itself
law name_comp:
  for +part: String
  for +e: {D.name(part) == True{} : Bool}
  {P.comp_of(part) == P.CName{part} : P.Comp}

def name_comp(part, e):
  %Equal.sym(Bool, Bool.or(String.is_empty(part), String.eq(part, ".")), False{},
      Eq.not.true(Bool.or(String.is_empty(part), String.eq(part, ".")),
        Eq.and.left(Bool.not(Bool.or(String.is_empty(part), String.eq(part, "."))),
          Bool.not(String.eq(part, "..")), e)))
    : {Bool.pick(P.Comp, _, P.CSkip{}, Bool.pick(P.Comp, String.eq(part, ".."), P.CUp{}, P.CName{part}))
      == P.CName{part} : P.Comp}
  %Equal.sym(Bool, String.eq(part, ".."), False{},
      Eq.not.true(String.eq(part, ".."),
        Eq.and.right(Bool.not(Bool.or(String.is_empty(part), String.eq(part, "."))),
          Bool.not(String.eq(part, "..")), e)))
    : {Bool.pick(P.Comp, _, P.CUp{}, P.CName{part}) == P.CName{part} : P.Comp}
  {==}

# a climb is not a name
law name_not_up:
  for +part: String
  for +e: {D.name(part) == True{} : Bool}
  {String.eq(part, "..") == False{} : Bool}

def name_not_up(part, e):
  Eq.not.true(String.eq(part, ".."),
    Eq.and.right(Bool.not(Bool.or(String.is_empty(part), String.eq(part, "."))), Bool.not(String.eq(part, "..")), e))

# a name walked and then climbed off leaves the state there was
law cancel:
  for st: P.Walk
  for +part: String
  for +e: {D.name(part) == True{} : Bool}
  {P.norm.step(P.norm.step(st, part), "..") == st : P.Walk}

def cancel(st, part, e):
  match st:
    case P.Walk{+abs, +out}:
      %Equal.sym(P.Comp, P.comp_of(part), P.CName{part}, name_comp(part, e))
        : {P.norm.step(P.norm.go(P.Walk{abs, out}, _), "..") == P.Walk{abs, out} : P.Walk}
      %Equal.sym(Bool, String.eq(part, ".."), False{}, name_not_up(part, e))
        : {P.Walk{abs, P.up.back(_, part, out)} == P.Walk{abs, out} : P.Walk}
      {==}

# ---------------------------------------------------------------------------
# a normal form walked

# the pushes a step of a relative walk makes, unwound, are the step made on
# the unwinding
law unwind_climb:
  for +out: List<&2, String>
  for +st: P.Walk
  for +e: {kepts(out) == True{} : Bool}
  {unwind(P.up(False{}, out), st) == P.norm.step(unwind(out, st), "..") : P.Walk}

# once it is known whether the last kept component is itself a climb
law unwind_climb.kept:
  for +h: String
  for +t: List<&2, String>
  for +st: P.Walk
  for b: Bool
  for +eb: {String.eq(h, "..") == b : Bool}
  for +e: {kept(h) == True{} : Bool}
  {unwind(P.up.back(b, h, t), st) == P.norm.step(unwind(h <> t, st), "..") : P.Walk}

def unwind_climb.kept(h, t, st, b, eb, e):
  match b:
    case True{}:
      {==}
    case False{}:
      +en = Equal.trans(Bool, D.name(h), Bool.or(String.eq(h, ".."), D.name(h)), True{},
        Equal.cong(Bool, Bool, x => Bool.or(x, D.name(h)), False{}, String.eq(h, ".."),
          Equal.sym(Bool, String.eq(h, ".."), False{}, eb)),
        Eq.and.right(solid(h), Bool.or(String.eq(h, ".."), D.name(h)), e))
      Equal.sym(P.Walk, P.norm.step(P.norm.step(unwind(t, st), h), ".."), unwind(t, st),
        cancel(unwind(t, st), h, en))

def unwind_climb(out, st, e):
  match out:
    case []:
      {==}
    case +h <> +t:
      unwind_climb.kept(h, t, st, String.eq(h, ".."), {==}, Eq.and.left(kept(h), kepts(t), e))

# a step that skips leaves any state
law skip:
  for st: P.Walk
  {P.norm.go(st, P.CSkip{}) == st : P.Walk}

def skip(st):
  match st:
    case P.Walk{_abs, _out}:
      {==}

# a step of a relative walk unwinds to the same step on the unwinding, told by
# the two questions that classify a component
law unwind_step.arm:
  for +out: List<&2, String>
  for +part: String
  for +st: P.Walk
  for blank: Bool
  for +eb: {Bool.or(String.is_empty(part), String.eq(part, ".")) == blank : Bool}
  for up: Bool
  for +eu: {String.eq(part, "..") == up : Bool}
  for +e: {kepts(out) == True{} : Bool}
  {unwind(outof(P.norm.go(P.Walk{False{}, out},
      Bool.pick(P.Comp, blank, P.CSkip{}, Bool.pick(P.Comp, up, P.CUp{}, P.CName{part})))), st)
    == P.norm.go(unwind(out, st),
      Bool.pick(P.Comp, blank, P.CSkip{}, Bool.pick(P.Comp, up, P.CUp{}, P.CName{part}))) : P.Walk}

def unwind_step.arm(out, part, st, blank, eb, up, eu, e):
  match blank:
    case True{}:
      Equal.sym(P.Walk, P.norm.go(unwind(out, st), P.CSkip{}), unwind(out, st), skip(unwind(out, st)))
    case False{}:
      match up:
        case True{}:
          Equal.trans(P.Walk, unwind(P.up(False{}, out), st), P.norm.step(unwind(out, st), ".."),
            P.norm.go(unwind(out, st), P.CUp{}), unwind_climb(out, st, e), {==})
        case False{}:
          %Equal.sym(Bool, Bool.or(String.is_empty(part), String.eq(part, ".")), False{}, eb)
            : {P.norm.go(unwind(out, st),
                Bool.pick(P.Comp, _, P.CSkip{}, Bool.pick(P.Comp, String.eq(part, ".."), P.CUp{}, P.CName{part})))
              == P.norm.go(unwind(out, st), P.CName{part}) : P.Walk}
          %Equal.sym(Bool, String.eq(part, ".."), False{}, eu)
            : {P.norm.go(unwind(out, st), Bool.pick(P.Comp, _, P.CUp{}, P.CName{part}))
              == P.norm.go(unwind(out, st), P.CName{part}) : P.Walk}
          {==}

# a step of a relative walk unwinds to the same step on the unwinding
law unwind_step:
  for +out: List<&2, String>
  for +part: String
  for +st: P.Walk
  for +e: {kepts(out) == True{} : Bool}
  {unwind(next(out, part), st) == P.norm.step(unwind(out, st), part) : P.Walk}

def unwind_step(out, part, st, e):
  unwind_step.arm(out, part, st, Bool.or(String.is_empty(part), String.eq(part, ".")), {==},
    String.eq(part, ".."), {==}, e)

# ---------------------------------------------------------------------------
# a whole relative walk

# a relative walk stays one
law walk_relative:
  for q: List<&2, String>
  for +out: List<&2, String>
  {P.norm.walk(q, P.Walk{False{}, out})
    == P.Walk{False{}, outof(P.norm.walk(q, P.Walk{False{}, out}))} : P.Walk}

def walk_relative(q, out):
  match q:
    case []:
      {==}
    case +c <> +cs:
      +there = step_relative(out, P.comp_of(c))
      %Equal.sym(P.Walk, P.norm.step(P.Walk{False{}, out}, c), P.Walk{False{}, next(out, c)}, there)
        : {P.norm.walk(cs, _) == P.Walk{False{}, outof(P.norm.walk(cs, _))} : P.Walk}
      walk_relative(cs, next(out, c))

# what a step keeps, by the two questions that classify the component
law next_kept.arm:
  for +out: List<&2, String>
  for +part: String
  for blank: Bool
  for +eb: {Bool.or(String.is_empty(part), String.eq(part, ".")) == blank : Bool}
  for up: Bool
  for +eu: {String.eq(part, "..") == up : Bool}
  for +free: {S.clear(part, '/') == True{} : Bool}
  for +e: {kepts(out) == True{} : Bool}
  {kepts(outof(P.norm.go(P.Walk{False{}, out},
      Bool.pick(P.Comp, blank, P.CSkip{}, Bool.pick(P.Comp, up, P.CUp{}, P.CName{part}))))) == True{} : Bool}

# what a climb keeps
law up_kept:
  for out: List<&2, String>
  for +e: {kepts(out) == True{} : Bool}
  {kepts(P.up(False{}, out)) == True{} : Bool}

# once it is known whether the last kept component is itself a climb
law up_kept.arm:
  for +h: String
  for +t: List<&2, String>
  for b: Bool
  for +e: {kepts(h <> t) == True{} : Bool}
  {kepts(P.up.back(b, h, t)) == True{} : Bool}

def up_kept.arm(h, t, b, e):
  match b:
    case True{}:
      e
    case False{}:
      Eq.and.right(kept(h), kepts(t), e)

def up_kept(out, e):
  match out:
    case []:
      {==}
    case +h <> +t:
      up_kept.arm(h, t, String.eq(h, ".."), e)

# a component that is neither blank nor a climb, and free of separators, is kept
law name_kept:
  for +part: String
  for +eb: {Bool.or(String.is_empty(part), String.eq(part, ".")) == False{} : Bool}
  for +eu: {String.eq(part, "..") == False{} : Bool}
  for +free: {S.clear(part, '/') == True{} : Bool}
  {kept(part) == True{} : Bool}

def name_kept(part, eb, eu, free):
  %Equal.sym(Bool, String.is_empty(part), False{}, or_left(String.is_empty(part), String.eq(part, "."), eb))
    : {Bool.and(Bool.and(Bool.not(_), S.clear(part, '/')), Bool.or(String.eq(part, ".."), D.name(part)))
      == True{} : Bool}
  %Equal.sym(Bool, S.clear(part, '/'), True{}, free)
    : {Bool.and(_, Bool.or(String.eq(part, ".."), D.name(part))) == True{} : Bool}
  %Equal.sym(Bool, String.eq(part, ".."), False{}, eu)
    : {Bool.or(_, Bool.and(Bool.not(Bool.or(String.is_empty(part), String.eq(part, "."))), Bool.not(_)))
      == True{} : Bool}
  %Equal.sym(Bool, Bool.or(String.is_empty(part), String.eq(part, ".")), False{}, eb)
    : {Bool.and(Bool.not(_), True{}) == True{} : Bool}
  {==}

def next_kept.arm(out, part, blank, eb, up, eu, free, e):
  match blank:
    case True{}:
      e
    case False{}:
      match up:
        case True{}:
          up_kept(out, e)
        case False{}:
          %Equal.sym(Bool, kept(part), True{}, name_kept(part, eb, eu, free))
            : {Bool.and(_, kepts(out)) == True{} : Bool}
          e

# every component a walk keeps is kept
law walk_kept:
  for q: List<&2, String>
  for +out: List<&2, String>
  for +free: {S.clear.all(q, '/') == True{} : Bool}
  for +e: {kepts(out) == True{} : Bool}
  {kepts(outof(P.norm.walk(q, P.Walk{False{}, out}))) == True{} : Bool}

def walk_kept(q, out, free, e):
  match q:
    case []:
      e
    case +c <> +cs:
      %Equal.sym(P.Walk, P.norm.step(P.Walk{False{}, out}, c), P.Walk{False{}, next(out, c)},
          step_relative(out, P.comp_of(c)))
        : {kepts(outof(P.norm.walk(cs, _))) == True{} : Bool}
      walk_kept(cs, next(out, c), Eq.and.right(S.clear(c, '/'), S.clear.all(cs, '/'), free),
        next_kept.arm(out, c, Bool.or(String.is_empty(c), String.eq(c, ".")), {==}, String.eq(c, ".."), {==},
          Eq.and.left(S.clear(c, '/'), S.clear.all(cs, '/'), free), e))

# what a relative walk kept, unwound, is the same walk made from there
law replay:
  for q: List<&2, String>
  for +out: List<&2, String>
  for +st: P.Walk
  for +free: {S.clear.all(q, '/') == True{} : Bool}
  for +e: {kepts(out) == True{} : Bool}
  {unwind(outof(P.norm.walk(q, P.Walk{False{}, out})), st) == P.norm.walk(q, unwind(out, st)) : P.Walk}

def replay(q, out, st, free, e):
  match q:
    case []:
      {==}
    case +c <> +cs:
      +rest = Eq.and.right(S.clear(c, '/'), S.clear.all(cs, '/'), free)
      +here = next_kept.arm(out, c, Bool.or(String.is_empty(c), String.eq(c, ".")), {==}, String.eq(c, ".."), {==},
        Eq.and.left(S.clear(c, '/'), S.clear.all(cs, '/'), free), e)
      %Equal.sym(P.Walk, P.norm.step(P.Walk{False{}, out}, c), P.Walk{False{}, next(out, c)},
          step_relative(out, P.comp_of(c)))
        : {unwind(outof(P.norm.walk(cs, _)), st) == P.norm.walk(cs, P.norm.step(unwind(out, st), c)) : P.Walk}
      Equal.trans(P.Walk,
        unwind(outof(P.norm.walk(cs, P.Walk{False{}, next(out, c)})), st),
        P.norm.walk(cs, unwind(next(out, c), st)),
        P.norm.walk(cs, P.norm.step(unwind(out, st), c)),
        replay(cs, next(out, c), st, rest, here),
        Equal.cong(P.Walk, P.Walk, x => P.norm.walk(cs, x),
          unwind(next(out, c), st), P.norm.step(unwind(out, st), c), unwind_step(out, c, st, e)))

# ---------------------------------------------------------------------------
# a normal form

# the kept components in order, walked, are the pushes unwound
law reverse_walk:
  for out: List<&2, String>
  for +acc: List<&2, String>
  for +st: P.Walk
  {P.norm.walk(List.reverse.go(&2, String, out, acc), st) == P.norm.walk(acc, unwind(out, st)) : P.Walk}

def reverse_walk(out, acc, st):
  match out:
    case []:
      {==}
    case +h <> +t:
      reverse_walk(t, h <> acc, st)

# the kept components in order are solid
law reverse_solid:
  for out: List<&2, String>
  for +acc: List<&2, String>
  for +e: {kepts(out) == True{} : Bool}
  for +ea: {solids(acc) == True{} : Bool}
  {solids(List.reverse.go(&2, String, out, acc)) == True{} : Bool}

def reverse_solid(out, acc, e, ea):
  match out:
    case []:
      ea
    case +h <> +t:
      reverse_solid(t, h <> acc, Eq.and.right(kept(h), kepts(t), e),
        S.and_true(solid(h), solids(acc),
          Eq.and.left(solid(h), Bool.or(String.eq(h, ".."), D.name(h)), Eq.and.left(kept(h), kepts(t), e)), ea))

# a join of solid components that there are some of is not empty
law join_full:
  for +x: String
  for r: List<&2, String>
  for +e: {solid(x) == True{} : Bool}
  {String.is_empty(String.join.go(r, x, "/")) == False{} : Bool}

def join_full(x, r, e):
  match x:
    case SNil{}:
      Eq.bit.absurd(&2, {String.is_empty(String.join.go(r, SNil{}, "/")) == False{} : Bool}, e)
    case SCon{+h, +t}:
      match r:
        case []:
          {==}
        case _y <> _q:
          {==}

# the relative normal form of solid components, walked, is them walked
law rel_walk:
  for xs: List<&2, String>
  for +st: P.Walk
  for +e: {solids(xs) == True{} : Bool}
  {P.norm.walk(String.split(P.norm.rel(String.join(xs, "/")), '/'), st) == P.norm.walk(xs, st) : P.Walk}

# and split, is solid components
law rel_solid:
  for xs: List<&2, String>
  for +e: {solids(xs) == True{} : Bool}
  {solids(String.split(P.norm.rel(String.join(xs, "/")), '/')) == True{} : Bool}

# a join of solid components is its own relative normal form
law rel_join:
  for +x: String
  for +r: List<&2, String>
  for +e: {solids(x <> r) == True{} : Bool}
  {P.norm.rel(String.join.go(r, x, "/")) == String.join.go(r, x, "/") : String}

def rel_join(x, r, e):
  %Equal.sym(Bool, String.is_empty(String.join.go(r, x, "/")), False{},
      join_full(x, r, Eq.and.left(solid(x), solids(r), e)))
    : {Bool.pick(String, _, ".", String.join.go(r, x, "/")) == String.join.go(r, x, "/") : String}
  {==}

def rel_walk(xs, st, e):
  match xs:
    case []:
      skip(st)
    case +x <> +r:
      %Equal.sym(String, P.norm.rel(String.join.go(r, x, "/")), String.join.go(r, x, "/"), rel_join(x, r, e))
        : {P.norm.walk(String.split(_, '/'), st) == P.norm.walk(x <> r, st) : P.Walk}
      Equal.cong(List<&2, String>, P.Walk, z => P.norm.walk(z, st),
        String.split(String.join.go(r, x, "/"), '/'), x <> r, split_join(r, x, e))

def rel_solid(xs, e):
  match xs:
    case []:
      {==}
    case +x <> +r:
      %Equal.sym(String, P.norm.rel(String.join.go(r, x, "/")), String.join.go(r, x, "/"), rel_join(x, r, e))
        : {solids(String.split(_, '/')) == True{} : Bool}
      %Equal.sym(List<&2, String>, String.split(String.join.go(r, x, "/"), '/'), x <> r, split_join(r, x, e))
        : {solids(_) == True{} : Bool}
      e

# what a relative walk of a path keeps
def keeps(+path: String) -> List<&2, String>:
  outof(P.norm.walk(String.split(path, '/'), P.Walk{False{}, []}))

# the components of its normal form
def parts(+path: String) -> List<&2, String>:
  List.reverse(&2, String, keeps(path))

# they are solid
law parts_solid:
  for +path: String
  {solids(parts(path)) == True{} : Bool}

def parts_solid(path):
  reverse_solid(keeps(path), [], walk_kept(String.split(path, '/'), [], S.split_clear(path, '/'), {==}), {==})

# a relative path's normal form is its kept components joined
law norm_parts:
  for +path: String
  for +e: {String.starts_with(path, "/") == False{} : Bool}
  {P.norm(path) == P.norm.rel(String.join(parts(path), "/")) : String}

def norm_parts(path, e):
  %Equal.sym(Bool, String.starts_with(path, "/"), False{}, e)
    : {P.norm.fin(P.norm.walk(String.split(path, '/'), P.Walk{_, []})) == P.norm.rel(String.join(parts(path), "/"))
      : String}
  Equal.cong(P.Walk, String, x => P.norm.fin(x),
    P.norm.walk(String.split(path, '/'), P.Walk{False{}, []}), P.Walk{False{}, keeps(path)},
    walk_relative(String.split(path, '/'), []))

# a relative path's normal form, walked, is the path walked
law norm_walk:
  for +path: String
  for +st: P.Walk
  for +e: {String.starts_with(path, "/") == False{} : Bool}
  {P.norm.walk(String.split(P.norm(path), '/'), st) == P.norm.walk(String.split(path, '/'), st) : P.Walk}

def norm_walk(path, st, e):
  %Equal.sym(String, P.norm(path), P.norm.rel(String.join(parts(path), "/")), norm_parts(path, e))
    : {P.norm.walk(String.split(_, '/'), st) == P.norm.walk(String.split(path, '/'), st) : P.Walk}
  Equal.trans(P.Walk,
    P.norm.walk(String.split(P.norm.rel(String.join(parts(path), "/")), '/'), st),
    P.norm.walk(parts(path), st),
    P.norm.walk(String.split(path, '/'), st),
    rel_walk(parts(path), st, parts_solid(path)),
    Equal.trans(P.Walk,
      P.norm.walk(parts(path), st),
      unwind(keeps(path), st),
      P.norm.walk(String.split(path, '/'), st),
      reverse_walk(keeps(path), [], st),
      replay(String.split(path, '/'), [], st, S.split_clear(path, '/'), {==})))

# ---------------------------------------------------------------------------
# the way back

# a climb ahead of the climbs is a climb after them
law climb_shift:
  for here: List<&2, String>
  for +path: List<&2, String>
  {P.back.climb(here, ".." <> path) == ".." <> P.back.climb(here, path) : List<&2, String>}

def climb_shift(here, path):
  match here:
    case []:
      {==}
    case _h <> +t:
      Equal.cong(List<&2, String>, List<&2, String>, x => ".." <> x,
        P.back.climb(t, ".." <> path), ".." <> P.back.climb(t, path), climb_shift(t, path))

# the climbs off a directory, walked from in it, leave the path walked from
# outside it
law climb_walk:
  for here: List<&2, String>
  for +path: List<&2, String>
  for +st: P.Walk
  for +e: {D.names(here) == True{} : Bool}
  {P.norm.walk(P.back.climb(here, path), P.norm.walk(here, st)) == P.norm.walk(path, st) : P.Walk}

def climb_walk(here, path, st, e):
  match here:
    case []:
      {==}
    case +h <> +t:
      +one = Eq.and.left(D.name(h), D.names(t), e)
      %climb_shift(t, path)
        : {P.norm.walk(_, P.norm.walk(t, P.norm.step(st, h))) == P.norm.walk(path, st) : P.Walk}
      Equal.trans(P.Walk,
        P.norm.walk(P.back.climb(t, ".." <> path), P.norm.walk(t, P.norm.step(st, h))),
        P.norm.walk(".." <> path, P.norm.step(st, h)),
        P.norm.walk(path, st),
        climb_walk(t, ".." <> path, P.norm.step(st, h), Eq.and.right(D.name(h), D.names(t), e)),
        Equal.cong(P.Walk, P.Walk, x => P.norm.walk(path, x),
          P.norm.step(P.norm.step(st, h), ".."), st, cancel(st, h, one)))

# the way back from a directory, walked from in it, is the path walked
law go_walk:
  for here: List<&2, String>
  for +path: List<&2, String>
  for +st: P.Walk
  for +e: {D.names(here) == True{} : Bool}
  {P.norm.walk(P.back.go(here, path), P.norm.walk(here, st)) == P.norm.walk(path, st) : P.Walk}

# once it is known whether the two go on together
law go_walk.arm:
  for +hh: String
  for +ht: List<&2, String>
  for +ph: String
  for +pt: List<&2, String>
  for +st: P.Walk
  for b: Bool
  for +eb: {String.eq(hh, ph) == b : Bool}
  for +e: {D.names(hh <> ht) == True{} : Bool}
  for ih: {P.norm.walk(P.back.go(ht, pt), P.norm.walk(ht, P.norm.step(st, hh)))
    == P.norm.walk(pt, P.norm.step(st, hh)) : P.Walk}
  {P.norm.walk(P.back.step(b, _u => P.back.go(ht, pt), _v => P.back.climb(hh <> ht, ph <> pt)),
      P.norm.walk(hh <> ht, st)) == P.norm.walk(ph <> pt, st) : P.Walk}

def go_walk.arm(hh, ht, ph, pt, st, b, eb, e, ih):
  match b:
    case True{}:
      %S.string_eq_true(hh, ph, eb)
        : {P.norm.walk(P.back.go(ht, pt), P.norm.walk(ht, P.norm.step(st, hh)))
          == P.norm.walk(pt, P.norm.step(st, _)) : P.Walk}
      ih
    case False{}:
      climb_walk(hh <> ht, ph <> pt, st, e)

def go_walk(here, path, st, e):
  match here:
    case []:
      {==}
    case +hh <> +ht:
      match path:
        case []:
          climb_walk(hh <> ht, [], st, e)
        case +ph <> +pt:
          go_walk.arm(hh, ht, ph, pt, st, String.eq(hh, ph), {==}, e,
            go_walk(ht, pt, P.norm.step(st, hh), Eq.and.right(D.name(hh), D.names(ht), e)))

# the climbs off a directory ahead of solid components are solid
law climb_solid:
  for here: List<&2, String>
  for +path: List<&2, String>
  for +e: {solids(path) == True{} : Bool}
  {solids(P.back.climb(here, path)) == True{} : Bool}

def climb_solid(here, path, e):
  match here:
    case []:
      e
    case _h <> +t:
      climb_solid(t, path, e)

# the way back to solid components is solid
law go_solid:
  for here: List<&2, String>
  for +path: List<&2, String>
  for +e: {solids(path) == True{} : Bool}
  {solids(P.back.go(here, path)) == True{} : Bool}

# once it is known whether the two go on together
law go_solid.arm:
  for +hh: String
  for +ht: List<&2, String>
  for +ph: String
  for +pt: List<&2, String>
  for b: Bool
  for +e: {solids(ph <> pt) == True{} : Bool}
  for ih: {solids(P.back.go(ht, pt)) == True{} : Bool}
  {solids(P.back.step(b, _u => P.back.go(ht, pt), _v => P.back.climb(hh <> ht, ph <> pt))) == True{} : Bool}

def go_solid.arm(hh, ht, ph, pt, b, e, ih):
  match b:
    case True{}:
      ih
    case False{}:
      climb_solid(hh <> ht, ph <> pt, e)

def go_solid(here, path, e):
  match here:
    case []:
      e
    case +hh <> +ht:
      match path:
        case []:
          climb_solid(hh <> ht, [], e)
        case +ph <> +pt:
          go_solid.arm(hh, ht, ph, pt, String.eq(hh, ph), e,
            go_solid(ht, pt, Eq.and.right(solid(ph), solids(pt), e)))
