# proofs of laws/AddTakesOnePackage.bend
import Base
import ../src/check/eq.bend as Eq
import ../src/check/str.bend as Str
import ../src/add/package.bend as P
import ../src/add/plan.bend as AP
import ../src/add/world.bend as A
import ../src/ez/named.bend as Named
import ../src/git/git.bend as Git
import ../src/ledger/manifest.bend as M
import ../src/lock/up.bend as Up
import ../src/pkg/pkg.bend as K
import ../src/toml/toml.bend as T
import ../src/ws/workspace.bend as W
import ../laws/AddPinsChosenRef.bend as Chosen
import ../laws/AddTakesOnePackage.bend as Laws

# ---------------------------------------------------------------------------
# what a step leaves alone

# LAW: settling a package leaves the rest of the World
law settled_bare:
  for w: A.World
  for e: String
  for o: String
  {Laws.bare(A.settled(w, e, o)) == Laws.bare(w) : A.World}

def settled_bare(w, _e, _o):
  match w:
    case A.World{A.Args{_t, _r, _en, _rn, _ow}, _h, _hm, _l, _i, _rs, _hs}:
      {==}

# LAW: and so does aiming the add at a ref of the same target
law aimed_bare:
  for w: A.World
  for r: String
  {Laws.bare(A.aimed(w, A.target(w), r)) == Laws.bare(w) : A.World}

def aimed_bare(w, _r):
  match w:
    case A.World{A.Args{_t, _rr, _en, _rn, _ow}, _h, _hm, _l, _i, _rs, _hs}:
      {==}

# LAW: whether or not the name is free, going on leaves the rest
law free_bare:
  for b: Bool
  for e: String
  for +k: String
  for +w: A.World
  for +v: A.World
  for p: {Laws.bare(v) == Laws.bare(w) : A.World}
  {Laws.bare(Laws.went(P.go.free(b, e, k, w), v)) == Laws.bare(w) : A.World}

def free_bare(b, e, k, w, _v, p):
  match b:
    case True{}:
      settled_bare(w, e, k)
    case False{}:
      p

law lone_bare:
  for b: Bool
  for +e: String
  for +k: String
  for +own: W.Ledger
  for +w: A.World
  for +v: A.World
  for p: {Laws.bare(v) == Laws.bare(w) : A.World}
  {Laws.bare(Laws.went(P.go.lone(b, e, k, own, w), v)) == Laws.bare(w) : A.World}

def lone_bare(b, e, k, own, w, v, p):
  match b:
    case True{}:
      settled_bare(w, e, "")
    case False{}:
      free_bare(P.free(w, own, M.find(A.deps(w), k)), e, k, w, v, p)

law open_bare:
  for b: Bool
  for +ns: List<&2, String>
  for +e: String
  for +own: W.Ledger
  for +w: A.World
  for +v: A.World
  for p: {Laws.bare(v) == Laws.bare(w) : A.World}
  {Laws.bare(Laws.went(P.go.open(b, ns, e, own, w), v)) == Laws.bare(w) : A.World}

def open_bare(b, ns, e, own, w, v, p):
  match b:
    case True{}:
      p
    case False{}:
      lone_bare(Bool.and(List.is_empty(&2, String, W.ledger.dir(own)), P.alone(A.deps(w), w, own)), e,
        P.key(ns, P.called(own, A.fresh(w))), own, w, v, p)

law named_bare:
  for b: Bool
  for +e: String
  for +own: W.Ledger
  for +w: A.World
  for +v: A.World
  for p: {Laws.bare(v) == Laws.bare(w) : A.World}
  {Laws.bare(Laws.went(P.go.named(b, e, own, w), v)) == Laws.bare(w) : A.World}

def named_bare(b, e, own, w, v, p):
  match b:
    case True{}:
      settled_bare(w, e, "")
    case False{}:
      open_bare(Named.open(P.mine(A.deps(w), w, own), ""), P.mine(A.deps(w), w, own), e, own, w, v, p)

# LAW: a package going on leaves the rest
law go_bare:
  for +e: String
  for +own: W.Ledger
  for +w: A.World
  for +v: A.World
  for p: {Laws.bare(v) == Laws.bare(w) : A.World}
  {Laws.bare(Laws.went(P.go(e, own, w), v)) == Laws.bare(w) : A.World}

def go_bare(e, own, w, v, p):
  named_bare(Bool.not(String.is_empty(A.rename(w))), e, own, w, v, p)

law asked_bare:
  for got: Maybe<&2, W.Ledger>
  for +name: String
  for +w: A.World
  for +v: A.World
  for p: {Laws.bare(v) == Laws.bare(w) : A.World}
  {Laws.bare(Laws.went(P.asked(got, name, w), v)) == Laws.bare(w) : A.World}

def asked_bare(got, _name, w, v, p):
  match got:
    case None{}:
      p
    case Some{+own}:
      go_bare(P.entry(w, own), own, w, v, p)

law topmost_bare:
  for b: Bool
  for +w: A.World
  for +v: A.World
  for p: {Laws.bare(v) == Laws.bare(w) : A.World}
  {Laws.bare(Laws.went(P.topmost(b, w), v)) == Laws.bare(w) : A.World}

def topmost_bare(b, w, v, p):
  match b:
    case True{}:
      go_bare("", P.top(w), w, v, p)
    case False{}:
      p

law unasked_bare:
  for b: Bool
  for +w: A.World
  for +v: A.World
  for p: {Laws.bare(v) == Laws.bare(w) : A.World}
  {Laws.bare(Laws.went(P.unasked(b, w), v)) == Laws.bare(w) : A.World}

def unasked_bare(b, w, v, p):
  match b:
    case True{}:
      topmost_bare(P.topped(w), w, v, p)
    case False{}:
      go_bare(A.entry.arg(w), P.home(w, A.entry.arg(w)), w, v, p)

law single_bare:
  for b: Bool
  for +w: A.World
  for +v: A.World
  for p: {Laws.bare(v) == Laws.bare(w) : A.World}
  {Laws.bare(Laws.went(P.lone(b, w), v)) == Laws.bare(w) : A.World}

def single_bare(b, w, v, p):
  match b:
    case True{}:
      {==}
    case False{}:
      unasked_bare(String.is_empty(A.entry.arg(w)), w, v, p)

law chosen_bare:
  for b: Bool
  for +name: String
  for +w: A.World
  for +v: A.World
  for p: {Laws.bare(v) == Laws.bare(w) : A.World}
  {Laws.bare(Laws.went(P.chosen(b, name, w), v)) == Laws.bare(w) : A.World}

def chosen_bare(b, name, w, v, p):
  match b:
    case True{}:
      single_bare(List.is_empty(&2, W.Ledger, P.nested(AP.files(w))), w, v, p)
    case False{}:
      asked_bare(P.find(P.all(w), name), name, w, v, p)

law standing_bare:
  for d: AP.Verdict
  for +name: String
  for +w: A.World
  for +v: A.World
  for p: {Laws.bare(v) == Laws.bare(w) : A.World}
  {Laws.bare(Laws.went(P.standing(d, name, w), v)) == Laws.bare(w) : A.World}

def standing_bare(d, name, w, v, p):
  match d:
    case AP.Go{}:
      chosen_bare(String.is_empty(name), name, w, v, p)
    case AP.Pending{_qs}:
      p
    case AP.Stop{_why}:
      p

# LAW: looking in the checkout leaves the rest
law at_bare:
  for +name: String
  for +w: A.World
  for +v: A.World
  for p: {Laws.bare(v) == Laws.bare(w) : A.World}
  {Laws.bare(Laws.went(P.at(name, w), v)) == Laws.bare(w) : A.World}

def at_bare(name, w, v, p):
  standing_bare(AP.decide.tip(AP.tip(w), w), name, w, v, p)

law tagged_bare:
  for s: Up.Said
  for +name: String
  for +w: A.World
  {Laws.bare(Laws.went(P.tagged(s, name, w), w)) == Laws.bare(w) : A.World}

def tagged_bare(s, name, w):
  match s:
    case Up.Said{+text}:
      +ref = P.newest(name, Git.tag.names(Git.rows(String.lines(text))))
      Equal.trans(A.World, Laws.bare(Laws.went(P.at(name, A.aimed(w, A.target(w), ref)), w)),
        Laws.bare(A.aimed(w, A.target(w), ref)), Laws.bare(w),
        at_bare(name, A.aimed(w, A.target(w), ref), w,
          Equal.sym(A.World, Laws.bare(A.aimed(w, A.target(w), ref)), Laws.bare(w), aimed_bare(w, ref))),
        aimed_bare(w, ref))
    case Up.Unsaid{_why}:
      {==}
    case Up.Unasked{_ask}:
      {==}

law reffed_bare:
  for b: Bool
  for +name: String
  for +w: A.World
  {Laws.bare(Laws.went(P.reffed(b, name, w), w)) == Laws.bare(w) : A.World}

def reffed_bare(b, name, w):
  match b:
    case True{}:
      tagged_bare(AP.said(w, AP.QTags{}), name, w)
    case False{}:
      at_bare(name, w, w, {==})

law both_bare:
  for b: Bool
  for +name: String
  for +w: A.World
  {Laws.bare(Laws.went(P.step.both(b, name, w), w)) == Laws.bare(w) : A.World}

def both_bare(b, name, w):
  match b:
    case True{}:
      {==}
    case False{}:
      reffed_bare(Bool.and(Bool.not(String.is_empty(name)), String.is_empty(A.ref(w))), name, w)

law given_bare:
  for b: Bool
  for +name: String
  for +w: A.World
  {Laws.bare(Laws.went(P.step.given(b, name, w), w)) == Laws.bare(w) : A.World}

def given_bare(b, name, w):
  match b:
    case True{}:
      {==}
    case False{}:
      both_bare(Bool.and(Bool.not(String.is_empty(name)), Bool.not(String.is_empty(A.entry.arg(w)))), name, w)

law place_bare:
  for b: Bool
  for +name: String
  for +w: A.World
  {Laws.bare(Laws.went(P.step.place(b, name, w), w)) == Laws.bare(w) : A.World}

def place_bare(b, name, w):
  match b:
    case False{}:
      {==}
    case True{}:
      given_bare(Bool.and(Bool.not(String.is_empty(A.rename(w))),
        Bool.or(String.is_empty(name), Bool.not(String.is_empty(AP.early(w))))), name, w)

law read_bare:
  for r: M.Read
  for +name: String
  for +w: A.World
  {Laws.bare(Laws.went(P.step.read(r, name, w), w)) == Laws.bare(w) : A.World}

def read_bare(r, name, w):
  match r:
    case M.Bad{_why}:
      {==}
    case M.Good{_m}:
      place_bare(P.placed(A.place(w)), name, w)

law hub_bare:
  for b: Bool
  for +name: String
  for +w: A.World
  {Laws.bare(Laws.went(P.step.hub(b, name, w), w)) == Laws.bare(w) : A.World}

def hub_bare(b, _name, _w):
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

law of_bare:
  for b: Bool
  for +name: String
  for +w: A.World
  {Laws.bare(Laws.went(P.step.of(b, name, w), w)) == Laws.bare(w) : A.World}

def of_bare(b, name, w):
  match b:
    case True{}:
      hub_bare(String.is_empty(name), name, w)
    case False{}:
      read_bare(A.read(w), name, w)

def Laws.rest_kept(name, w):
  of_bare(A.named(w), name, w)

def Laws.each_added(_hd, tl):
  match tl:
    case []:
      {==}
    case _nx <> _tt:
      {==}

def Laws.one_name_one_package(hd, nx, tl, rename, n):
  %Equal.sym(Bool, String.is_empty(rename), False{}, n)
    : {Laws.adds(P.wanted.named(Bool.not(_), hd <> nx <> tl, rename)) == [] : List<&2, String>}
  {==}

# ---------------------------------------------------------------------------
# a repository with one package

law single_same:
  for d: AP.Verdict
  for +w: A.World
  for one: {P.nested(AP.files(w)) == [] : List<&2, W.Ledger>}
  {Laws.went(P.standing(d, "", w), w) == w : A.World}

def single_same(d, w, one):
  match d:
    case AP.Go{}:
      %Equal.sym(List<&2, W.Ledger>, P.nested(AP.files(w)), [], one)
        : {Laws.went(P.lone(List.is_empty(&2, W.Ledger, _), w), w) == w : A.World}
      {==}
    case AP.Pending{_qs}:
      {==}
    case AP.Stop{_why}:
      {==}

law given_same:
  for b: Bool
  for +w: A.World
  for one: {P.nested(AP.files(w)) == [] : List<&2, W.Ledger>}
  {Laws.went(P.step.given(b, "", w), w) == w : A.World}

def given_same(b, w, one):
  match b:
    case True{}:
      {==}
    case False{}:
      single_same(AP.decide.tip(AP.tip(w), w), w, one)

law place_same:
  for b: Bool
  for +w: A.World
  for one: {P.nested(AP.files(w)) == [] : List<&2, W.Ledger>}
  {Laws.went(P.step.place(b, "", w), w) == w : A.World}

def place_same(b, w, one):
  match b:
    case False{}:
      {==}
    case True{}:
      given_same(Bool.and(Bool.not(String.is_empty(A.rename(w))),
        Bool.or(True{}, Bool.not(String.is_empty(AP.early(w))))), w, one)

law read_same:
  for r: M.Read
  for +w: A.World
  for one: {P.nested(AP.files(w)) == [] : List<&2, W.Ledger>}
  {Laws.went(P.step.read(r, "", w), w) == w : A.World}

def read_same(r, w, one):
  match r:
    case M.Bad{_why}:
      {==}
    case M.Good{_m}:
      place_same(P.placed(A.place(w)), w, one)

law of_same:
  for b: Bool
  for +w: A.World
  for one: {P.nested(AP.files(w)) == [] : List<&2, W.Ledger>}
  {Laws.went(P.step.of(b, "", w), w) == w : A.World}

def of_same(b, w, one):
  match b:
    case True{}:
      {==}
    case False{}:
      read_same(A.read(w), w, one)

def Laws.one_package_as_given(w, one):
  of_same(A.named(w), w, one)

# ---------------------------------------------------------------------------
# hub packages

def Laws.hub_as_given(w, h):
  %Equal.sym(Bool, A.named(w), True{}, h) : {P.step.of(_, "", w) == P.Go{w} : P.Step}
  {==}

def Laws.hub_package_refused(name, w, h, n):
  %Equal.sym(Bool, A.named(w), True{}, h) : {Laws.stops(P.step.of(_, name, w)) == True{} : Bool}
  %Equal.sym(Bool, String.is_empty(name), False{}, n)
    : {Laws.stops(P.step.hub(_, name, w)) == True{} : Bool}
  {==}

# ---------------------------------------------------------------------------
# a package's own tags

def Laws.own_tag_taken(name, w, m, text, h, r, p, n, f, e, rn, t):
  +goal = P.at(name, A.aimed(w, A.target(w), P.newest(name, Git.tag.names(Git.rows(String.lines(text))))))
  %Equal.sym(Bool, A.named(w), False{}, h) : {P.step.of(_, name, w) == goal : P.Step}
  %Equal.sym(M.Read, A.read(w), M.Good{m}, r) : {P.step.read(_, name, w) == goal : P.Step}
  %Equal.sym(Bool, P.placed(A.place(w)), True{}, p) : {P.step.place(_, name, w) == goal : P.Step}
  %Equal.sym(String, A.rename(w), "", rn)
    : {P.step.given(Bool.and(Bool.not(String.is_empty(_)),
        Bool.or(String.is_empty(name), Bool.not(String.is_empty(AP.early(w))))), name, w) == goal : P.Step}
  %Equal.sym(Bool, String.is_empty(name), False{}, n)
    : {P.step.both(Bool.and(Bool.not(_), Bool.not(String.is_empty(A.entry.arg(w)))), name, w) == goal : P.Step}
  %Equal.sym(String, A.entry.arg(w), "", e)
    : {P.step.both(Bool.not(String.is_empty(_)), name, w) == goal : P.Step}
  %Equal.sym(Bool, String.is_empty(name), False{}, n)
    : {P.reffed(Bool.and(Bool.not(_), String.is_empty(A.ref(w))), name, w) == goal : P.Step}
  %Equal.sym(String, A.ref(w), "", f)
    : {P.reffed(String.is_empty(_), name, w) == goal : P.Step}
  %Equal.sym(Up.Said, AP.said(w, AP.QTags{}), Up.Said{text}, t) : {P.tagged(_, name, w) == goal : P.Step}
  {==}

def Laws.newest_is_chosen(name, tags, v):
  %Equal.sym(Bool, String.is_empty(Git.choose(P.versions(tags, name ++ "-"))), False{}, v)
    : {P.tag(_, name ++ "-", Git.choose(P.versions(tags, name ++ "-")))
      == (name ++ "-") ++ Git.choose(P.versions(tags, name ++ "-")) : String}
  {==}

def Laws.no_tag_no_ref(name, tags, v):
  %Equal.sym(Bool, String.is_empty(Git.choose(P.versions(tags, name ++ "-"))), True{}, v)
    : {P.tag(_, name ++ "-", Git.choose(P.versions(tags, name ++ "-"))) == "" : String}
  {==}

# LAW: what follows a prefix, put back behind it, is the text it was found in
law after_sound:
  for pre: String
  for text: String
  for +v: String
  for e: {P.after(pre, text) == Some{v} : Maybe<&2, String>}
  {pre ++ v == text : String}

def some.of(got: Maybe<&2, String>) -> String:
  match got:
    case None{}:
      ""
    case Some{text}:
      text

def some.is(got: Maybe<&2, String>) -> Bool:
  match got:
    case None{}:
      False{}
    case Some{_text}:
      True{}

law after_step:
  for b: Bool
  for +c: Char
  for +d: Char
  for +cs: String
  for +ds: String
  for +v: String
  for q: {Char.is_eq(c, d) == b : Bool}
  for e: {P.after.step(b, _u => P.after(cs, ds)) == Some{v} : Maybe<&2, String>}
  for ih: {P.after(cs, ds) == Some{v} : Maybe<&2, String>} -> {cs ++ v == ds : String}
  {SCon{c, cs ++ v} == SCon{d, ds} : String}

def after_step(b, c, d, cs, ds, v, q, e, ih):
  match b:
    case True{}:
      %Str.char_eq_true(c, d, q) : {SCon{c, cs ++ v} == SCon{_, ds} : String}
      Equal.cong(String, String, s => SCon{c, s}, cs ++ v, ds, ih(e))
    case False{}:
      Eq.bit.absurd(&2, {SCon{c, cs ++ v} == SCon{d, ds} : String},
        Equal.cong(Maybe<&2, String>, Bool, m => some.is(m), None{}, Some{v}, e))

def after_sound(pre, text, v, e):
  match pre text:
    case SNil{} +tt:
      Equal.sym(String, tt, v, Equal.cong(Maybe<&2, String>, String, m => some.of(m), Some{tt}, Some{v}, e))
    case SCon{+c, +cs} SNil{}:
      Eq.bit.absurd(&2, {SCon{c, cs ++ v} == "" : String},
        Equal.cong(Maybe<&2, String>, Bool, m => some.is(m), None{}, Some{v}, e))
    case SCon{+c, +cs} SCon{+d, +ds}:
      after_step(Char.is_eq(c, d), c, d, cs, ds, v, {==}, e, q => after_sound(cs, ds, v, q))

# `x` sits in `names`
def In(x: String, names: List<&2, String>) -> Type:
  &xs: List<&2, String> -> &ys: List<&2, String> ->
    {List.append(&2, String, xs, x <> ys) == names : List<&2, String>}

# LAW: a tag further along is in the list too
law in.there:
  for +h: String
  for +t: List<&2, String>
  for +x: String
  for ih: In(x, t)
  In(x, h <> t)

def in.there(h, t, x, ih):
  (xs, (ys, p)) = ih
  (h <> xs, (ys, Equal.cong(List<&2, String>, List<&2, String>, l => h <> l,
    List.append(&2, String, xs, x <> ys), t, p)))

def head(xs: List<&2, String>) -> String:
  match xs:
    case []:
      ""
    case hd <> _tl:
      hd

def tail(xs: List<&2, String>) -> List<&2, String>:
  match xs:
    case []:
      []
    case _hd <> tl:
      tl

# LAW: a version found is the first one there, or one further along
law versions.one:
  for +h: String
  for +t: List<&2, String>
  for +pre: String
  for +v: String
  for +x: String
  for +vs: List<&2, String>
  for a: {P.after(pre, h) == Some{x} : Maybe<&2, String>}
  for m: In(v, x <> vs)
  for ih: In(v, vs) -> In(pre ++ v, t)
  In(pre ++ v, h <> t)

law versions.split:
  for +h: String
  for +t: List<&2, String>
  for +pre: String
  for +v: String
  for +x: String
  for +vs: List<&2, String>
  for xs: List<&2, String>
  for +ys: List<&2, String>
  for a: {P.after(pre, h) == Some{x} : Maybe<&2, String>}
  for p: {List.append(&2, String, xs, v <> ys) == x <> vs : List<&2, String>}
  for ih: In(v, vs) -> In(pre ++ v, t)
  In(pre ++ v, h <> t)

def versions.split(h, t, pre, v, x, vs, xs, ys, a, p, ih):
  match xs:
    case []:
      ([], (t, Equal.cong(String, List<&2, String>, s => s <> t, pre ++ v, h,
        after_sound(pre, h, v,
          Equal.trans(Maybe<&2, String>, P.after(pre, h), Some{x}, Some{v}, a,
            Equal.cong(String, Maybe<&2, String>, s => Some{s}, x, v,
              Equal.sym(String, v, x,
                Equal.cong(List<&2, String>, String, l => head(l), v <> ys, x <> vs, p))))))))
    case _k <> +ks:
      in.there(h, t, pre ++ v, ih((ks, (ys,
        Equal.cong(List<&2, String>, List<&2, String>, l => tail(l),
          _k <> List.append(&2, String, ks, v <> ys), x <> vs, p)))))

def versions.one(h, t, pre, v, x, vs, a, m, ih):
  (xs, (ys, p)) = m
  versions.split(h, t, pre, v, x, vs, xs, ys, a, p, ih)

law versions.step:
  for got: Maybe<&2, String>
  for +h: String
  for +t: List<&2, String>
  for +pre: String
  for +v: String
  for +vs: List<&2, String>
  for a: {P.after(pre, h) == got : Maybe<&2, String>}
  for m: In(v, P.versions.put(got, vs))
  for ih: In(v, vs) -> In(pre ++ v, t)
  In(pre ++ v, h <> t)

def versions.step(got, h, t, pre, v, vs, a, m, ih):
  match got:
    case None{}:
      in.there(h, t, pre ++ v, ih(m))
    case Some{+x}:
      versions.one(h, t, pre, v, x, vs, a, m, ih)

# LAW: the prefix and a version found under it are one of the tags
law versions.mem:
  for +tags: List<&2, String>
  for +pre: String
  for +v: String
  for m: In(v, P.versions(tags, pre))
  In(pre ++ v, tags)

law versions.never:
  for +pre: String
  for +v: String
  for xs: List<&2, String>
  for ys: List<&2, String>
  for p: {List.append(&2, String, xs, v <> ys) == [] : List<&2, String>}
  In(pre ++ v, [])

def versions.never(pre, v, xs, ys, p):
  match xs:
    case []:
      Eq.bit.absurd(&1, In(pre ++ v, []),
        Equal.cong(List<&2, String>, Bool, l => List.is_empty(&2, String, l), v <> ys, [], p))
    case k <> ks:
      Eq.bit.absurd(&1, In(pre ++ v, []),
        Equal.cong(List<&2, String>, Bool, l => List.is_empty(&2, String, l),
          k <> List.append(&2, String, ks, v <> ys), [], p))

law versions.none:
  for +pre: String
  for +v: String
  for m: In(v, [])
  In(pre ++ v, [])

def versions.none(pre, v, m):
  (xs, (ys, p)) = m
  versions.never(pre, v, xs, ys, p)

def versions.mem(tags, pre, v, m):
  match tags:
    case []:
      versions.none(pre, v, m)
    case +h <> +t:
      versions.step(P.after(pre, h), h, t, pre, v, P.versions(t, pre), {==}, m, q => versions.mem(t, pre, v, q))

def Laws.newest_is_a_tag(name, tags, v):
  %Equal.sym(Bool, String.is_empty(Git.choose(P.versions(tags, name ++ "-"))), False{}, v)
    : In(P.tag(_, name ++ "-", Git.choose(P.versions(tags, name ++ "-"))), tags)
  versions.mem(tags, name ++ "-", Git.choose(P.versions(tags, name ++ "-")),
    Chosen.choose_is_a_tag(P.versions(tags, name ++ "-"), v))

# ---------------------------------------------------------------------------
# the package asked for

def found(got: Maybe<&2, W.Ledger>, +other: W.Ledger) -> W.Ledger:
  match got:
    case None{}:
      other
    case Some{own}:
      own

def is.found(got: Maybe<&2, W.Ledger>) -> Bool:
  match got:
    case None{}:
      False{}
    case Some{_own}:
      True{}

# `x` is one of these packages
def Held(x: W.Ledger, ls: List<&2, W.Ledger>) -> Type:
  &as: List<&2, W.Ledger> -> &bs: List<&2, W.Ledger> ->
    {List.append(&2, W.Ledger, as, x <> bs) == ls : List<&2, W.Ledger>}

# LAW: with one more in front, it still is
law held.cons:
  for +h: W.Ledger
  for +x: W.Ledger
  for +ls: List<&2, W.Ledger>
  for ih: Held(x, ls)
  Held(x, h <> ls)

def held.cons(h, x, ls, ih):
  (as, (bs, p)) = ih
  (h <> as, (bs, Equal.cong(List<&2, W.Ledger>, List<&2, W.Ledger>, l => h <> l,
    List.append(&2, W.Ledger, as, x <> bs), ls, p)))

law held.named:
  for b: Bool
  for +h: W.Ledger
  for +x: W.Ledger
  for +ls: List<&2, W.Ledger>
  for ih: Held(x, ls)
  Held(x, P.nested.named(b, h, ls))

def held.named(b, h, x, ls, ih):
  match b:
    case True{}:
      ih
    case False{}:
      held.cons(h, x, ls, ih)

law held.of:
  for got: Maybe<&2, W.Ledger>
  for +x: W.Ledger
  for +ls: List<&2, W.Ledger>
  for ih: Held(x, ls)
  Held(x, P.nested.of(got, ls))

def held.of(got, x, ls, ih):
  match got:
    case None{}:
      ih
    case Some{+h}:
      held.named(String.is_empty(W.ledger.name(h)), h, x, ls, ih)

law held.at:
  for dir: Maybe<&2, List<&2, String>>
  for +at: String
  for +text: String
  for +x: W.Ledger
  for +ls: List<&2, W.Ledger>
  for ih: Held(x, ls)
  Held(x, P.nested.at(dir, at, text, ls))

def held.at(dir, at, text, x, ls, ih):
  match dir:
    case None{}:
      ih
    case Some{_ds}:
      held.of(W.ledger.of(at, text), x, ls, ih)

# LAW: a file that reads as a package's ledger puts it in front
law held.here:
  for dir: Maybe<&2, List<&2, String>>
  for +at: String
  for +text: String
  for +own: W.Ledger
  for +ls: List<&2, W.Ledger>
  for d: {W.cut(W.segs.of(at), "ez.toml") == dir : Maybe<&2, List<&2, String>>}
  for l: {W.ledger.of(at, text) == Some{own} : Maybe<&2, W.Ledger>}
  for n: {String.is_empty(W.ledger.name(own)) == False{} : Bool}
  Held(own, P.nested.at(dir, at, text, ls))

law held.first:
  for +at: String
  for +text: String
  for +own: W.Ledger
  for +ls: List<&2, W.Ledger>
  for l: {W.ledger.of(at, text) == Some{own} : Maybe<&2, W.Ledger>}
  for n: {String.is_empty(W.ledger.name(own)) == False{} : Bool}
  Held(own, P.nested.of(W.ledger.of(at, text), ls))

def held.first(at, text, own, ls, l, n):
  %Equal.sym(Maybe<&2, W.Ledger>, W.ledger.of(at, text), Some{own}, l) : Held(own, P.nested.of(_, ls))
  %Equal.sym(Bool, String.is_empty(W.ledger.name(own)), False{}, n) : Held(own, P.nested.named(_, own, ls))
  ([], (ls, {==}))

def held.here(dir, at, text, own, ls, d, l, n):
  match dir:
    case None{}:
      +nn : String = T.value(W.pairs.of(T.sects(T.parse(text)), "package"), "name")
      +ww : Bool = W.sect.has(T.sects(T.parse(text)), "workspace")
      Eq.bit.absurd(&1, Held(own, ls),
        Equal.trans(Bool, False{}, is.found(W.ledger.of(at, text)), True{},
          Equal.cong(Maybe<&2, List<&2, String>>, Bool, m => is.found(W.ledger.go(m, nn, ww)), None{},
            W.cut(W.segs.of(at), "ez.toml"),
            Equal.sym(Maybe<&2, List<&2, String>>, W.cut(W.segs.of(at), "ez.toml"), None{}, d)),
          Equal.cong(Maybe<&2, W.Ledger>, Bool, m => is.found(m), W.ledger.of(at, text), Some{own}, l)))
    case Some{_ds}:
      held.first(at, text, own, ls, l, n)

def Laws.nested_found(xs, at, text, ys, own, l, n):
  match xs:
    case []:
      held.here(W.cut(W.segs.of(at), "ez.toml"), at, text, own, P.nested(ys), {==}, l, n)
    case K.Source{+a, +t} <> +tl:
      held.at(W.cut(W.segs.of(a), "ez.toml"), a, t, own,
        P.nested(List.append(&2, K.Source, tl, K.Source{at, text} <> ys)),
        Laws.nested_found(tl, at, text, ys, own, l, n))

law find_step:
  for b: Bool
  for +hd: W.Ledger
  for +tl: List<&2, W.Ledger>
  for +name: String
  for +own: W.Ledger
  for q: {String.eq(W.ledger.name(hd), name) == b : Bool}
  for f: {P.find.pick(b, hd, _u => P.find(tl, name)) == Some{own} : Maybe<&2, W.Ledger>}
  for ih: {P.find(tl, name) == Some{own} : Maybe<&2, W.Ledger>}
    -> {String.eq(W.ledger.name(own), name) == True{} : Bool}
  {String.eq(W.ledger.name(own), name) == True{} : Bool}

def find_step(b, hd, tl, name, own, q, f, ih):
  match b:
    case True{}:
      %Equal.cong(Maybe<&2, W.Ledger>, W.Ledger, m => found(m, hd), Some{hd}, Some{own}, f)
        : {String.eq(W.ledger.name(_), name) == True{} : Bool}
      q
    case False{}:
      ih(f)

def Laws.found_is_named(ls, name, own, f):
  match ls:
    case []:
      Eq.bit.absurd(&2, {String.eq(W.ledger.name(own), name) == True{} : Bool},
        Equal.cong(Maybe<&2, W.Ledger>, Bool, m => is.found(m), None{}, Some{own}, f))
    case +hd <> +tl:
      find_step(String.eq(W.ledger.name(hd), name), hd, tl, name, own, {==}, f,
        q => Laws.found_is_named(tl, name, own, q))

# LAW: once the checkout is there, a package named is asked for in it
law at_asked:
  for +name: String
  for +w: A.World
  for +got: Maybe<&2, W.Ledger>
  for n: {String.is_empty(name) == False{} : Bool}
  for v: {AP.decide.tip(AP.tip(w), w) == AP.Go{} : AP.Verdict}
  for f: {P.find(P.all(w), name) == got : Maybe<&2, W.Ledger>}
  {P.at(name, w) == P.asked(got, name, w) : P.Step}

def at_asked(name, w, got, n, v, f):
  %Equal.sym(AP.Verdict, AP.decide.tip(AP.tip(w), w), AP.Go{}, v)
    : {P.standing(_, name, w) == P.asked(got, name, w) : P.Step}
  %Equal.sym(Bool, String.is_empty(name), False{}, n)
    : {P.chosen(_, name, w) == P.asked(got, name, w) : P.Step}
  %Equal.sym(Maybe<&2, W.Ledger>, P.find(P.all(w), name), got, f)
    : {P.asked(_, name, w) == P.asked(got, name, w) : P.Step}
  {==}

def Laws.unknown_refused(name, w, n, v, f):
  at_asked(name, w, None{}, n, v, f)

# LAW: settling an entry gives the World that entry
law settled_entry:
  for w: A.World
  for e: String
  for k: String
  {A.entry.arg(A.settled(w, e, k)) == e : String}

def settled_entry(w, _e, _k):
  match w:
    case A.World{A.Args{_t, _r, _en, _rn, _ow}, _h, _hm, _l, _i, _rs, _hs}:
      {==}

law settled_own:
  for w: A.World
  for e: String
  for k: String
  {A.own(A.settled(w, e, k)) == k : String}

def settled_own(w, _e, _k):
  match w:
    case A.World{A.Args{_t, _r, _en, _rn, _ow}, _h, _hm, _l, _i, _rs, _hs}:
      {==}

law free_entry:
  for b: Bool
  for +e: String
  for +k: String
  for +w: A.World
  for g: {Laws.stops(P.go.free(b, e, k, w)) == False{} : Bool}
  {A.entry.arg(Laws.went(P.go.free(b, e, k, w), w)) == e : String}

def free_entry(b, e, k, w, g):
  match b:
    case True{}:
      settled_entry(w, e, k)
    case False{}:
      Eq.bit.absurd2(&2, {A.entry.arg(w) == e : String}, g)

law lone_entry:
  for b: Bool
  for +e: String
  for +k: String
  for +own: W.Ledger
  for +w: A.World
  for g: {Laws.stops(P.go.lone(b, e, k, own, w)) == False{} : Bool}
  {A.entry.arg(Laws.went(P.go.lone(b, e, k, own, w), w)) == e : String}

def lone_entry(b, e, k, own, w, g):
  match b:
    case True{}:
      settled_entry(w, e, "")
    case False{}:
      free_entry(P.free(w, own, M.find(A.deps(w), k)), e, k, w, g)

law open_entry:
  for b: Bool
  for +ns: List<&2, String>
  for +e: String
  for +own: W.Ledger
  for +w: A.World
  for g: {Laws.stops(P.go.open(b, ns, e, own, w)) == False{} : Bool}
  {A.entry.arg(Laws.went(P.go.open(b, ns, e, own, w), w)) == e : String}

def open_entry(b, ns, e, own, w, g):
  match b:
    case True{}:
      Eq.bit.absurd2(&2, {A.entry.arg(w) == e : String}, g)
    case False{}:
      lone_entry(Bool.and(List.is_empty(&2, String, W.ledger.dir(own)), P.alone(A.deps(w), w, own)), e,
        P.key(ns, P.called(own, A.fresh(w))), own, w, g)

law named_entry:
  for b: Bool
  for +e: String
  for +own: W.Ledger
  for +w: A.World
  for g: {Laws.stops(P.go.named(b, e, own, w)) == False{} : Bool}
  {A.entry.arg(Laws.went(P.go.named(b, e, own, w), w)) == e : String}

def named_entry(b, e, own, w, g):
  match b:
    case True{}:
      settled_entry(w, e, "")
    case False{}:
      open_entry(Named.open(P.mine(A.deps(w), w, own), ""), P.mine(A.deps(w), w, own), e, own, w, g)

# LAW: a step that is another's goes on as it does
law same_entry:
  for +st: P.Step
  for +e: String
  for +own: W.Ledger
  for +w: A.World
  for +q: {st == P.go(e, own, w) : P.Step}
  for g: {Laws.stops(st) == False{} : Bool}
  {A.entry.arg(Laws.went(st, w)) == e : String}

def same_entry(st, e, own, w, q, g):
  %Equal.sym(P.Step, st, P.go(e, own, w), q) : {A.entry.arg(Laws.went(_, w)) == e : String}
  named_entry(Bool.not(String.is_empty(A.rename(w))), e, own, w,
    Equal.trans(Bool, Laws.stops(P.go(e, own, w)), Laws.stops(st), False{},
      Equal.cong(P.Step, Bool, s => Laws.stops(s), P.go(e, own, w), st,
        Equal.sym(P.Step, st, P.go(e, own, w), q)), g))

def Laws.named_entry_taken(name, w, own, n, v, f, g):
  same_entry(P.at(name, w), P.entry(w, own), own, w, at_asked(name, w, Some{own}, n, v, f), g)

def Laws.no_top_refused(w, v, s, e, p):
  %Equal.sym(AP.Verdict, AP.decide.tip(AP.tip(w), w), AP.Go{}, v)
    : {Laws.stops(P.standing(_, "", w)) == True{} : Bool}
  %Equal.sym(Bool, List.is_empty(&2, W.Ledger, P.nested(AP.files(w))), False{}, s)
    : {Laws.stops(P.lone(_, w)) == True{} : Bool}
  %Equal.sym(String, A.entry.arg(w), "", e) : {Laws.stops(P.unasked(String.is_empty(_), w)) == True{} : Bool}
  %Equal.sym(Bool, P.topped(w), False{}, p) : {Laws.stops(P.topmost(_, w)) == True{} : Bool}
  {==}

# ---------------------------------------------------------------------------
# the section it goes in

law blank_pick:
  for b: Bool
  for +n: String
  for h: String
  for e: String
  for s: M.Source
  for +rest: M.Dep
  for q: {String.eq(n, "") == b : Bool}
  for ih: {M.dep.name(rest) == "" : String}
  {M.dep.name(M.find.pick(b, M.Dep{n, h, e, s}, rest)) == "" : String}

def blank_pick(b, n, h, e, s, rest, q, ih):
  match b:
    case True{}:
      Str.string_eq_true(n, "", q)
    case False{}:
      ih

# LAW: no dependency has no name
law find_blank:
  for ds: List<&2, M.Dep>
  {M.dep.name(M.find(ds, "")) == "" : String}

def find_blank(ds):
  match ds:
    case []:
      {==}
    case M.Dep{+n, h, e, s} <> +tl:
      blank_pick(String.eq(n, ""), n, h, e, s, M.find(tl, ""), {==}, find_blank(tl))

# LAW: the section of no name is free
law blank_free:
  for +w: A.World
  for +own: W.Ledger
  for +k: String
  for q: {k == "" : String}
  {P.free(w, own, M.find(A.deps(w), k)) == True{} : Bool}

def blank_free(w, own, k, q):
  %Equal.sym(String, k, "", q) : {P.free(w, own, M.find(A.deps(w), _)) == True{} : Bool}
  %Equal.sym(String, M.dep.name(M.find(A.deps(w), "")), "", find_blank(A.deps(w)))
    : {Bool.or(String.is_empty(_), P.same(w, own, M.find(A.deps(w), ""))) == True{} : Bool}
  {==}

law free_free:
  for b: Bool
  for +e: String
  for +k: String
  for +own: W.Ledger
  for +w: A.World
  for q: {P.free(w, own, M.find(A.deps(w), k)) == b : Bool}
  for o: {A.own(w) == "" : String}
  {P.free(w, own, M.find(A.deps(w), A.own(Laws.went(P.go.free(b, e, k, w), w)))) == True{} : Bool}

def free_free(b, e, k, own, w, q, o):
  match b:
    case True{}:
      %Equal.sym(String, A.own(A.settled(w, e, k)), k, settled_own(w, e, k))
        : {P.free(w, own, M.find(A.deps(w), _)) == True{} : Bool}
      q
    case False{}:
      blank_free(w, own, A.own(w), o)

law lone_free:
  for b: Bool
  for +e: String
  for +k: String
  for +own: W.Ledger
  for +w: A.World
  for o: {A.own(w) == "" : String}
  {P.free(w, own, M.find(A.deps(w), A.own(Laws.went(P.go.lone(b, e, k, own, w), w)))) == True{} : Bool}

def lone_free(b, e, k, own, w, o):
  match b:
    case True{}:
      blank_free(w, own, A.own(A.settled(w, e, "")), settled_own(w, e, ""))
    case False{}:
      free_free(P.free(w, own, M.find(A.deps(w), k)), e, k, own, w, {==}, o)

law open_free:
  for b: Bool
  for +ns: List<&2, String>
  for +e: String
  for +own: W.Ledger
  for +w: A.World
  for o: {A.own(w) == "" : String}
  {P.free(w, own, M.find(A.deps(w), A.own(Laws.went(P.go.open(b, ns, e, own, w), w)))) == True{} : Bool}

def open_free(b, ns, e, own, w, o):
  match b:
    case True{}:
      blank_free(w, own, A.own(w), o)
    case False{}:
      lone_free(Bool.and(List.is_empty(&2, String, W.ledger.dir(own)), P.alone(A.deps(w), w, own)), e,
        P.key(ns, P.called(own, A.fresh(w))), own, w, o)

law named_free:
  for b: Bool
  for +e: String
  for +own: W.Ledger
  for +w: A.World
  for o: {A.own(w) == "" : String}
  {P.free(w, own, M.find(A.deps(w), A.own(Laws.went(P.go.named(b, e, own, w), w)))) == True{} : Bool}

def named_free(b, e, own, w, o):
  match b:
    case True{}:
      blank_free(w, own, A.own(A.settled(w, e, "")), settled_own(w, e, ""))
    case False{}:
      open_free(Named.open(P.mine(A.deps(w), w, own), ""), P.mine(A.deps(w), w, own), e, own, w, o)

def Laws.others_kept(entry, own, w, o):
  named_free(Bool.not(String.is_empty(A.rename(w))), entry, own, w, o)

def Laws.section_kept(entry, hd, tl, pkg, ww, nn, w, rn, m, f):
  +own : W.Ledger = W.Ledger{hd <> tl, pkg, ww}
  +goal : P.Step = P.Go{A.settled(w, entry, nn)}
  %Equal.sym(String, A.rename(w), "", rn)
    : {P.go.named(Bool.not(String.is_empty(_)), entry, own, w) == goal : P.Step}
  %Equal.sym(List<&2, String>, P.mine(A.deps(w), w, own), [nn], m)
    : {P.go.open(Named.open(_, ""), _, entry, own, w) == goal : P.Step}
  %Equal.sym(Bool, P.free(w, own, M.find(A.deps(w), nn)), True{}, f)
    : {P.go.free(_, entry, nn, w) == goal : P.Step}
  {==}

def Laws.own_name_taken(entry, hd, tl, pkg, ww, w, rn, m, b, f):
  +own : W.Ledger = W.Ledger{hd <> tl, pkg, ww}
  +goal : P.Step = P.Go{A.settled(w, entry, pkg)}
  +leaf = Named.leaf(W.segs.text(hd <> tl))
  +back = Bool.pick(String, String.is_empty(leaf), A.fresh(w), leaf)
  %Equal.sym(String, A.rename(w), "", rn)
    : {P.go.named(Bool.not(String.is_empty(_)), entry, own, w) == goal : P.Step}
  %Equal.sym(List<&2, String>, P.mine(A.deps(w), w, own), [], m)
    : {P.go.open(Named.open(_, ""), _, entry, own, w) == goal : P.Step}
  %Equal.sym(Bool, Named.bare(pkg), True{}, b)
    : {P.go.free(P.free(w, own, M.find(A.deps(w), Bool.pick(String, _, pkg, back))), entry,
        Bool.pick(String, _, pkg, back), w) == goal : P.Step}
  %Equal.sym(Bool, P.free(w, own, M.find(A.deps(w), pkg)), True{}, f)
    : {P.go.free(_, entry, pkg, w) == goal : P.Step}
  {==}
