# proofs of laws/TreeShowsEveryImport.bend
import Base
import ../src/check/eq.bend as Eq
import ../src/check/str.bend as Str
import ../src/toml/toml.bend as T
import ../src/lock/lock.bend as L
import ../src/pkg/pkg.bend as K
import ../src/tree/world.bend as TW
import ../src/tree/walk.bend as Walk
import ../src/tree/plan.bend as TP
import ../laws/TreeShowsEveryImport.bend as Laws
import ./lemmas/NatAtMost.bend as Nats
import ./lemmas/TreeWalk.bend as Left
import ./lemmas/WalkReach.bend as Reach

# LAW: an `and` that holds has a left that holds
law and_l:
  for a: Bool
  for b: Bool
  for e: {Bool.and(a, b) == True{} : Bool}
  {a == True{} : Bool}

def and_l(a, b, e):
  match a:
    case True{}:
      {==}
    case False{}:
      e

# LAW: and a right that does
law and_r:
  for a: Bool
  for b: Bool
  for e: {Bool.and(a, b) == True{} : Bool}
  {b == True{} : Bool}

def and_r(a, b, e):
  match a:
    case True{}:
      e
    case False{}:
      Eq.bit.absurd(&2, {b == True{} : Bool}, e)

# LAW: two that hold do so together
law and_both:
  for a: Bool
  for b: Bool
  for ea: {a == True{} : Bool}
  for eb: {b == True{} : Bool}
  {Bool.and(a, b) == True{} : Bool}

def and_both(a, b, ea, eb):
  match a:
    case True{}:
      eb
    case False{}:
      ea

# ---------------------------------------------------------------------------
# what is left to lay out

# whether a package is still to be laid out under another. Proof vocabulary.
def pend(todo: List<&2, Walk.Item>, +up: String, +hash: String) -> Bool:
  match todo:
    case []:
      False{}
    case Walk.Item{_lead, _stem, +over, +mine} <> t:
      +rest = pend(t, up, hash)
      Bool.or(Bool.and(String.eq(over, up), String.eq(mine, hash)), rest)

# LAW: a package drawn as the last or not is the same package
law pend_item:
  for last: Bool
  for +stem: String
  for +over: String
  for +mine: String
  for +t: List<&2, Walk.Item>
  for +up: String
  for +hash: String
  {pend(Walk.item(last, stem, over, mine) <> t, up, hash)
    == Bool.or(Bool.and(String.eq(over, up), String.eq(mine, hash)), pend(t, up, hash)) : Bool}

def pend_item(last, stem, over, mine, t, up, hash):
  match last:
    case True{}:
      {==}
    case False{}:
      {==}

# LAW: every package of a list is to be laid out under the package the list
# is of
law pend_items:
  for ks: List<&2, String>
  for +up: String
  for +stem: String
  for +hash: String
  for e: {L.seen.holds(ks, hash) == True{} : Bool}
  {pend(Walk.items(up, stem, ks), up, hash) == True{} : Bool}

def pend_items(ks, up, stem, hash, e):
  match ks:
    case []:
      e
    case +h <> +t:
      +rest = pend(Walk.items(up, stem, t), up, hash)
      +head = Bool.and(String.eq(up, up), String.eq(h, hash))
      %Equal.sym(Bool, pend(Walk.items(up, stem, h <> t), up, hash), Bool.or(head, rest),
        pend_item(List.is_empty(&2, String, t), stem, up, h, Walk.items(up, stem, t), up, hash))
        : {_ == True{} : Bool}
      Reach.any_both(String.eq(h, hash), L.seen.holds(t, hash), Bool.or(head, rest),
        a => Reach.or_l(head, rest,
          and_both(String.eq(up, up), String.eq(h, hash), Eq.string_eq_self(up), a)),
        b => Reach.or_r(head, rest, pend_items(t, up, stem, hash, b)), e)

# LAW: a package at the head of a list, or in the rest of it, is in the list
law only_step:
  for here: Bool
  for hit: Bool
  for more: Bool
  for held: Bool
  for f: {more == True{} : Bool} -> {Bool.and(here, held) == True{} : Bool}
  for e: {Bool.or(Bool.and(here, hit), more) == True{} : Bool}
  {Bool.and(here, L.any.step(hit, _u => held)) == True{} : Bool}

def only_step(here, hit, more, held, f, e):
  match here hit:
    case True{} True{}:
      {==}
    case True{} False{}:
      f(e)
    case False{} True{}:
      f(e)
    case False{} False{}:
      f(e)

# LAW: and nothing else is, nor under another
law pend_items_only:
  for ks: List<&2, String>
  for +over: String
  for +stem: String
  for +up: String
  for +hash: String
  for +e: {pend(Walk.items(over, stem, ks), up, hash) == True{} : Bool}
  {Bool.and(String.eq(over, up), L.seen.holds(ks, hash)) == True{} : Bool}

def pend_items_only(ks, over, stem, up, hash, e):
  match ks:
    case []:
      Eq.bit.absurd(&2, {Bool.and(String.eq(over, up), L.seen.holds([], hash)) == True{} : Bool}, e)
    case +h <> +t:
      only_step(String.eq(over, up), String.eq(h, hash), pend(Walk.items(over, stem, t), up, hash),
        L.seen.holds(t, hash), x => pend_items_only(t, over, stem, up, hash, x),
        (%pend_item(List.is_empty(&2, String, t), stem, over, h, Walk.items(over, stem, t), up, hash)
          : {_ == True{} : Bool}
        e))

# LAW: what is to be laid out still is with more after it
law pend_left:
  for xs: List<&2, Walk.Item>
  for +ys: List<&2, Walk.Item>
  for +up: String
  for +hash: String
  for e: {pend(xs, up, hash) == True{} : Bool}
  {pend(List.append(&2, Walk.Item, xs, ys), up, hash) == True{} : Bool}

def pend_left(xs, ys, up, hash, e):
  match xs:
    case []:
      Eq.bit.absurd(&2, {pend(ys, up, hash) == True{} : Bool}, e)
    case Walk.Item{_lead, _stem, +over, +mine} <> +t:
      +head = Bool.and(String.eq(over, up), String.eq(mine, hash))
      +rest = pend(List.append(&2, Walk.Item, t, ys), up, hash)
      Reach.or_both(head, pend(t, up, hash), Bool.or(head, rest),
        a => Reach.or_l(head, rest, a),
        b => Reach.or_r(head, rest, pend_left(t, ys, up, hash, b)), e)

# LAW: and with more ahead of it
law pend_right:
  for xs: List<&2, Walk.Item>
  for +ys: List<&2, Walk.Item>
  for +up: String
  for +hash: String
  for +e: {pend(ys, up, hash) == True{} : Bool}
  {pend(List.append(&2, Walk.Item, xs, ys), up, hash) == True{} : Bool}

def pend_right(xs, ys, up, hash, e):
  match xs:
    case []:
      e
    case Walk.Item{_lead, _stem, +over, +mine} <> +t:
      Reach.or_r(Bool.and(String.eq(over, up), String.eq(mine, hash)),
        pend(List.append(&2, Walk.Item, t, ys), up, hash), pend_right(t, ys, up, hash, e))

# LAW: what is to be laid out of two lists is of one of them
law pend_split:
  for xs: List<&2, Walk.Item>
  for +ys: List<&2, Walk.Item>
  for +up: String
  for +hash: String
  for e: {pend(List.append(&2, Walk.Item, xs, ys), up, hash) == True{} : Bool}
  {Bool.or(pend(xs, up, hash), pend(ys, up, hash)) == True{} : Bool}

def pend_split(xs, ys, up, hash, e):
  match xs:
    case []:
      e
    case Walk.Item{_lead, _stem, +over, +mine} <> +t:
      +head = Bool.and(String.eq(over, up), String.eq(mine, hash))
      +mid = pend(t, up, hash)
      +last = pend(ys, up, hash)
      +goal = Bool.or(Bool.or(head, mid), last)
      Reach.or_both(head, pend(List.append(&2, Walk.Item, t, ys), up, hash), goal,
        a => Reach.or_l(Bool.or(head, mid), last, Reach.or_l(head, mid, a)),
        b => Reach.or_both(mid, last, goal,
          c => Reach.or_l(Bool.or(head, mid), last, Reach.or_r(head, mid, c)),
          d => Reach.or_r(Bool.or(head, mid), last, d), pend_split(t, ys, up, hash, b)), e)

# ---------------------------------------------------------------------------
# a walk with fuel enough

# LAW: it lays out all that was to be
law walk_lays:
  for fuel: Nat
  for todo: List<&2, Walk.Item>
  for +seen: List<&2, String>
  for +gs: List<&2, Walk.Node>
  for +up: String
  for +hash: String
  for +enough: {Nat.is_le(Left.need(todo, seen, gs), fuel) == True{} : Bool}
  for e: {pend(todo, up, hash) == True{} : Bool}
  {Laws.under(Walk.walk(fuel, todo, seen, gs), up, hash) == True{} : Bool}

def walk_lays(fuel, todo, seen, gs, up, hash, enough, e):
  match fuel todo:
    case 0n Nil{}:
      e
    case 0n Con{+h, +t}:
      Eq.bit.absurd(&2, {Laws.under(Walk.walk(0n, h <> t, seen, gs), up, hash) == True{} : Bool}, enough)
    case 1n+_f Nil{}:
      e
    case 1n+ +f Con{Walk.Item{_lead, +stem, +over, +mine}, +t}:
      +new = Walk.items(mine, stem, Walk.fresh(L.seen.holds(seen, mine), Walk.kids.of(gs, mine)))
      +todo = List.append(&2, Walk.Item, new, t)
      +head = Bool.and(String.eq(over, up), String.eq(mine, hash))
      +rest = Laws.under(Walk.walk(f, todo, mine <> seen, gs), up, hash)
      Reach.or_both(head, pend(t, up, hash), Bool.or(head, rest),
        a => Reach.or_l(head, rest, a),
        b => Reach.or_r(head, rest, walk_lays(f, todo, mine <> seen, gs, up, hash,
          Left.need_step(f, t, seen, gs, mine, stem, enough), pend_right(new, t, up, hash, b))), e)

# LAW: under a package with its first row at this one, all of its imports;
# and under one whose first row is further on, what the rest has
law imports_at:
  for hit: Bool
  for +f: Nat
  for +t: List<&2, Walk.Item>
  for +seen: List<&2, String>
  for +gs: List<&2, Walk.Node>
  for +stem: String
  for +mine: String
  for +pack: String
  for +hash: String
  for +at: {String.eq(mine, pack) == hit : Bool}
  for +enough: {Nat.is_le(Left.need(List.append(&2, Walk.Item,
    Walk.items(mine, stem, Walk.fresh(L.seen.holds(seen, mine), Walk.kids.of(gs, mine))), t),
    mine <> seen, gs), f) == True{} : Bool}
  for +new: {L.seen.holds(seen, pack) == False{} : Bool}
  for +has: {L.seen.holds(Walk.kids.of(gs, pack), hash) == True{} : Bool}
  for more: {L.seen.holds(mine <> seen, pack) == False{} : Bool}
    -> {Laws.shown(Walk.walk(f, List.append(&2, Walk.Item,
      Walk.items(mine, stem, Walk.fresh(L.seen.holds(seen, mine), Walk.kids.of(gs, mine))), t),
      mine <> seen, gs), pack) == True{} : Bool}
    -> {Laws.under(Walk.walk(f, List.append(&2, Walk.Item,
      Walk.items(mine, stem, Walk.fresh(L.seen.holds(seen, mine), Walk.kids.of(gs, mine))), t),
      mine <> seen, gs), pack, hash) == True{} : Bool}
  for e: {L.any.step(hit, _u => Laws.shown(Walk.walk(f, List.append(&2, Walk.Item,
    Walk.items(mine, stem, Walk.fresh(L.seen.holds(seen, mine), Walk.kids.of(gs, mine))), t),
    mine <> seen, gs), pack)) == True{} : Bool}
  {Laws.under(Walk.walk(f, List.append(&2, Walk.Item,
    Walk.items(mine, stem, Walk.fresh(L.seen.holds(seen, mine), Walk.kids.of(gs, mine))), t),
    mine <> seen, gs), pack, hash) == True{} : Bool}

def imports_at(hit, f, t, seen, gs, stem, mine, pack, hash, at, enough, new, has, more, e):
  match hit:
    case True{}:
      +kids = Walk.fresh(L.seen.holds(seen, mine), Walk.kids.of(gs, mine))
      +here : {pack == mine : String} = Equal.sym(String, mine, pack, Str.string_eq_true(mine, pack, at))
      walk_lays(f, List.append(&2, Walk.Item, Walk.items(mine, stem, kids), t), mine <> seen, gs,
        pack, hash, enough,
        pend_left(Walk.items(mine, stem, kids), t, pack, hash,
          (%here : {pend(Walk.items(_, stem, Walk.fresh(L.seen.holds(seen, _), Walk.kids.of(gs, _))),
            pack, hash) == True{} : Bool}
          (%Equal.sym(Bool, L.seen.holds(seen, pack), False{}, new)
            : {pend(Walk.items(pack, stem, Walk.fresh(_, Walk.kids.of(gs, pack))), pack, hash)
              == True{} : Bool}
          pend_items(Walk.kids.of(gs, pack), pack, stem, hash, has)))))
    case False{}:
      more((%Equal.sym(Bool, String.eq(mine, pack), False{}, at)
        : {L.any.step(_, _u => L.seen.holds(seen, pack)) == False{} : Bool}
      new), e)

# LAW: a package the walk gives its first row has its imports under it
law walk_imports:
  for fuel: Nat
  for todo: List<&2, Walk.Item>
  for +seen: List<&2, String>
  for +gs: List<&2, Walk.Node>
  for +pack: String
  for +hash: String
  for +enough: {Nat.is_le(Left.need(todo, seen, gs), fuel) == True{} : Bool}
  for +new: {L.seen.holds(seen, pack) == False{} : Bool}
  for +has: {L.seen.holds(Walk.kids.of(gs, pack), hash) == True{} : Bool}
  for e: {Laws.shown(Walk.walk(fuel, todo, seen, gs), pack) == True{} : Bool}
  {Laws.under(Walk.walk(fuel, todo, seen, gs), pack, hash) == True{} : Bool}

def walk_imports(fuel, todo, seen, gs, pack, hash, enough, new, has, e):
  match fuel todo:
    case 0n Nil{}:
      e
    case 0n Con{_h, _t}:
      e
    case 1n+_f Nil{}:
      e
    case 1n+ +f Con{Walk.Item{_lead, +stem, +over, +mine}, +t}:
      +kids = Walk.fresh(L.seen.holds(seen, mine), Walk.kids.of(gs, mine))
      +todo = List.append(&2, Walk.Item, Walk.items(mine, stem, kids), t)
      +fine = Left.need_step(f, t, seen, gs, mine, stem, enough)
      Reach.or_r(Bool.and(String.eq(over, pack), String.eq(mine, hash)),
        Laws.under(Walk.walk(f, todo, mine <> seen, gs), pack, hash),
        imports_at(String.eq(mine, pack), f, t, seen, gs, stem, mine, pack, hash, {==}, fine, new, has,
          a => b => walk_imports(f, todo, mine <> seen, gs, pack, hash, fine, a, has, b), e))

# ---------------------------------------------------------------------------
# nothing else

# LAW: the packages laid out under one are among its imports
law fresh_only:
  for met: Bool
  for +ks: List<&2, String>
  for +hash: String
  for e: {L.seen.holds(Walk.fresh(met, ks), hash) == True{} : Bool}
  {L.seen.holds(ks, hash) == True{} : Bool}

def fresh_only(met, ks, hash, e):
  match met:
    case True{}:
      Eq.bit.absurd(&2, {L.seen.holds(ks, hash) == True{} : Bool}, e)
    case False{}:
      e

# LAW: so one laid out under a package is an import of it
law laid_only:
  for +mine: String
  for +up: String
  for +hash: String
  for +met: Bool
  for +gs: List<&2, Walk.Node>
  for +e: {Bool.and(String.eq(mine, up), L.seen.holds(Walk.fresh(met, Walk.kids.of(gs, mine)), hash))
    == True{} : Bool}
  {L.seen.holds(Walk.kids.of(gs, up), hash) == True{} : Bool}

def laid_only(mine, up, hash, met, gs, e):
  +held = L.seen.holds(Walk.fresh(met, Walk.kids.of(gs, mine)), hash)
  %Str.string_eq_true(mine, up, and_l(String.eq(mine, up), held, e))
    : {L.seen.holds(Walk.kids.of(gs, _), hash) == True{} : Bool}
  fresh_only(met, Walk.kids.of(gs, mine), hash, and_r(String.eq(mine, up), held, e))

# LAW: a row is one that was to be laid out, or an import of the package it
# is under
law walk_only:
  for fuel: Nat
  for todo: List<&2, Walk.Item>
  for +seen: List<&2, String>
  for +gs: List<&2, Walk.Node>
  for +up: String
  for +hash: String
  for e: {Laws.under(Walk.walk(fuel, todo, seen, gs), up, hash) == True{} : Bool}
  {Bool.or(pend(todo, up, hash), L.seen.holds(Walk.kids.of(gs, up), hash)) == True{} : Bool}

def walk_only(fuel, todo, seen, gs, up, hash, e):
  match fuel todo:
    case 0n +todo:
      Eq.bit.absurd(&2, {Bool.or(pend(todo, up, hash), L.seen.holds(Walk.kids.of(gs, up), hash))
        == True{} : Bool}, e)
    case 1n+_f Nil{}:
      Eq.bit.absurd(&2, {Bool.or(pend([], up, hash), L.seen.holds(Walk.kids.of(gs, up), hash))
        == True{} : Bool}, e)
    case 1n+ +f Con{Walk.Item{_lead, +stem, +over, +mine}, +t}:
      +met = L.seen.holds(seen, mine)
      +kids = Walk.fresh(met, Walk.kids.of(gs, mine))
      +new = Walk.items(mine, stem, kids)
      +todo = List.append(&2, Walk.Item, new, t)
      +head = Bool.and(String.eq(over, up), String.eq(mine, hash))
      +far = pend(t, up, hash)
      +own = L.seen.holds(Walk.kids.of(gs, up), hash)
      +goal = Bool.or(Bool.or(head, far), own)
      Reach.or_both(head, Laws.under(Walk.walk(f, todo, mine <> seen, gs), up, hash), goal,
        a => Reach.or_l(Bool.or(head, far), own, Reach.or_l(head, far, a)),
        b => Reach.or_both(pend(todo, up, hash), own, goal,
          c => Reach.or_both(pend(new, up, hash), far, goal,
            d => Reach.or_r(Bool.or(head, far), own,
              laid_only(mine, up, hash, met, gs, pend_items_only(kids, mine, stem, up, hash, d))),
            g => Reach.or_l(Bool.or(head, far), own, Reach.or_r(head, far, g)),
            pend_split(new, t, up, hash, c)),
          h => Reach.or_r(Bool.or(head, far), own, h),
          walk_only(f, todo, mine <> seen, gs, up, hash, b)), e)

# ---------------------------------------------------------------------------
# the tree

# LAW: nothing has a row before the walk, so all the imports are left
law left_all:
  for gs: List<&2, Walk.Node>
  {Left.left(gs, []) == Walk.imports(gs) : Nat}

def left_all(gs):
  match gs:
    case []:
      {==}
    case Walk.Node{_h, +ks} <> +t:
      Equal.cong(Nat, Nat, x => Nat.add(List.length(&2, String, ks), x), Left.left(t, []),
        Walk.imports(t), left_all(t))

# LAW: as many rows are to be laid out as the tree has packages to start from
law starts_length:
  for ks: List<&2, String>
  {List.length(&2, Walk.Item, Walk.items("", "", ks)) == List.length(&2, String, ks) : Nat}

def starts_length(ks):
  match ks:
    case []:
      {==}
    case +h <> +t:
      Equal.cong(Nat, Nat, x => 1n+x, List.length(&2, Walk.Item, Walk.items("", "", t)),
        List.length(&2, String, t), starts_length(t))

# LAW: a number is at most itself
law le_self:
  for a: Nat
  {Nat.is_le(a, a) == True{} : Bool}

def le_self(a):
  match a:
    case 0n:
      {==}
    case 1n+p:
      le_self(p)

# LAW: the tree's fuel is what its walk needs
law rows_enough:
  for +starts: List<&2, String>
  for +gs: List<&2, Walk.Node>
  {Nat.is_le(Left.need(Walk.items("", "", starts), [], gs),
    Nat.add(List.length(&2, String, starts), Walk.imports(gs))) == True{} : Bool}

def rows_enough(starts, gs):
  +todo = List.length(&2, Walk.Item, Walk.items("", "", starts))
  +fuel = Nat.add(List.length(&2, String, starts), Walk.imports(gs))
  %Equal.sym(Nat, Left.left(gs, []), Walk.imports(gs), left_all(gs))
    : {Nat.is_le(Nat.add(todo, _), fuel) == True{} : Bool}
  %Equal.sym(Nat, todo, List.length(&2, String, starts), starts_length(starts))
    : {Nat.is_le(Nat.add(_, Walk.imports(gs)), fuel) == True{} : Bool}
  le_self(fuel)

def Laws.tree_shows_starts(starts, gs, hash, start):
  walk_lays(Nat.add(List.length(&2, String, starts), Walk.imports(gs)), Walk.items("", "", starts), [], gs,
    "", hash, rows_enough(starts, gs), pend_items(starts, "", "", hash, start))

def Laws.tree_shows_imports(starts, gs, pack, in_tree, hash, imports):
  walk_imports(Nat.add(List.length(&2, String, starts), Walk.imports(gs)), Walk.items("", "", starts), [],
    gs, pack, hash, rows_enough(starts, gs), {==}, imports, in_tree)

def Laws.tree_shows_nothing_else(starts, gs, up, hash, row):
  +own = L.seen.holds(Walk.kids.of(gs, up), hash)
  +first = Bool.and(String.eq("", up), L.seen.holds(starts, hash))
  Reach.or_both(pend(Walk.items("", "", starts), up, hash), own, Bool.or(first, own),
    a => Reach.or_l(first, own, pend_items_only(starts, "", "", up, hash, a)),
    b => Reach.or_r(first, own, b),
    walk_only(Nat.add(List.length(&2, String, starts), Walk.imports(gs)), Walk.items("", "", starts), [],
      gs, up, hash, row))

# ---------------------------------------------------------------------------
# the packages in order

# LAW: which of two packages is looked at first does not matter
law any_swap:
  for a: Bool
  for b: Bool
  for c: Bool
  {L.any.step(a, _u => L.any.step(b, _v => c)) == L.any.step(b, _u => L.any.step(a, _v => c)) : Bool}

def any_swap(a, b, c):
  match a b:
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}

# LAW: a package placed at the head of a list or behind it is in the list,
# with what was there
law ins_put_keeps:
  for le: Bool
  for +mine: String
  for +h: String
  for +t: List<&2, String>
  for +rest: List<&2, String>
  for +hash: String
  for +e: {L.seen.holds(rest, hash)
    == L.any.step(String.eq(mine, hash), _u => L.seen.holds(t, hash)) : Bool}
  {L.seen.holds(TP.ins.put(le, mine, h, t, rest), hash)
    == L.any.step(String.eq(mine, hash), _u => L.seen.holds(h <> t, hash)) : Bool}

def ins_put_keeps(le, mine, h, t, rest, hash, e):
  match le:
    case True{}:
      {==}
    case False{}:
      %Equal.sym(Bool, L.seen.holds(rest, hash),
        L.any.step(String.eq(mine, hash), _u => L.seen.holds(t, hash)), e)
        : {L.any.step(String.eq(h, hash), _u => _)
          == L.any.step(String.eq(mine, hash), _u => L.seen.holds(h <> t, hash)) : Bool}
      any_swap(String.eq(h, hash), String.eq(mine, hash), L.seen.holds(t, hash))

# LAW: a package placed in order is in the list, with what was there
law ins_keeps:
  for +ls: List<&2, L.Name>
  for +mine: String
  for ks: List<&2, String>
  for +hash: String
  {L.seen.holds(TP.ins(ls, mine, ks), hash)
    == L.any.step(String.eq(mine, hash), _u => L.seen.holds(ks, hash)) : Bool}

def ins_keeps(ls, mine, ks, hash):
  match ks:
    case []:
      {==}
    case +h <> +t:
      ins_put_keeps(String.is_le(TP.label(ls, mine), TP.label(ls, h)), mine, h, t, TP.ins(ls, mine, t),
        hash, ins_keeps(ls, mine, t, hash))

# LAW: putting a list in order keeps its packages
law sort_keeps:
  for +ls: List<&2, L.Name>
  for ks: List<&2, String>
  for +hash: String
  {L.seen.holds(TP.sort(ls, ks), hash) == L.seen.holds(ks, hash) : Bool}

def sort_keeps(ls, ks, hash):
  match ks:
    case []:
      {==}
    case +h <> +t:
      Equal.trans(Bool, L.seen.holds(TP.ins(ls, h, TP.sort(ls, t)), hash),
        L.any.step(String.eq(h, hash), _u => L.seen.holds(TP.sort(ls, t), hash)),
        L.any.step(String.eq(h, hash), _u => L.seen.holds(t, hash)),
        ins_keeps(ls, h, TP.sort(ls, t), hash),
        Equal.cong(Bool, Bool, x => L.any.step(String.eq(h, hash), _u => x),
          L.seen.holds(TP.sort(ls, t), hash), L.seen.holds(t, hash), sort_keeps(ls, t, hash)))

# LAW: a package the rest of a list has adds nothing at its head
law twice:
  for hit: Bool
  for +h: String
  for +t: List<&2, String>
  for +hash: String
  for +at: {String.eq(h, hash) == hit : Bool}
  for +dup: {L.seen.holds(t, h) == True{} : Bool}
  {L.seen.holds(t, hash) == L.any.step(hit, _u => L.seen.holds(t, hash)) : Bool}

def twice(hit, h, t, hash, at, dup):
  match hit:
    case True{}:
      %Str.string_eq_true(h, hash, at) : {L.seen.holds(t, _) == True{} : Bool}
      dup
    case False{}:
      {==}

# LAW: a package left out because the rest has it is still in the list
law once_put_keeps:
  for dup: Bool
  for +h: String
  for +t: List<&2, String>
  for +rest: List<&2, String>
  for +hash: String
  for +at: {L.seen.holds(t, h) == dup : Bool}
  for +e: {L.seen.holds(rest, hash) == L.seen.holds(t, hash) : Bool}
  {L.seen.holds(TP.once.put(dup, h, rest), hash) == L.seen.holds(h <> t, hash) : Bool}

def once_put_keeps(dup, h, t, rest, hash, at, e):
  match dup:
    case True{}:
      Equal.trans(Bool, L.seen.holds(rest, hash), L.seen.holds(t, hash), L.seen.holds(h <> t, hash), e,
        twice(String.eq(h, hash), h, t, hash, {==}, at))
    case False{}:
      Equal.cong(Bool, Bool, x => L.any.step(String.eq(h, hash), _u => x), L.seen.holds(rest, hash),
        L.seen.holds(t, hash), e)

# LAW: each package once is the same packages
law once_keeps:
  for ks: List<&2, String>
  for +hash: String
  {L.seen.holds(TP.once(ks), hash) == L.seen.holds(ks, hash) : Bool}

def once_keeps(ks, hash):
  match ks:
    case []:
      {==}
    case +h <> +t:
      once_put_keeps(L.seen.holds(t, h), h, t, TP.once(t), hash, {==}, once_keeps(t, hash))

def Laws.tree_order_keeps(ls, ks, hash):
  Equal.trans(Bool, L.seen.holds(TP.sort(ls, TP.once(ks)), hash), L.seen.holds(TP.once(ks), hash),
    L.seen.holds(ks, hash), sort_keeps(ls, TP.once(ks), hash), once_keeps(ks, hash))

# ---------------------------------------------------------------------------
# what a package imports

# LAW: a package's node is the one its files give: it is the first of the
# graph, or one further on
law reads_at:
  for hit: Bool
  for +ls: List<&2, L.Name>
  for +ns: List<&2, L.Name>
  for +files: List<&2, TW.Seen>
  for +h: String
  for +t: List<&2, String>
  for +pack: String
  for +hash: String
  for +at: {String.eq(h, pack) == hit : Bool}
  for locked: {L.any.step(hit, _u => L.seen.holds(t, pack)) == True{} : Bool}
  for more: {L.seen.holds(t, pack) == True{} : Bool}
    -> {L.seen.holds(Walk.kids.of(TP.graph(ls, ns, files, t), pack), hash)
      == L.seen.holds(L.kids.in(ns, TP.texts(files, pack)), hash) : Bool}
  {L.seen.holds(Walk.kids.at(hit, TP.tidy(ls, L.kids.in(ns, TP.texts(files, h))),
    Walk.kids.of(TP.graph(ls, ns, files, t), pack)), hash)
    == L.seen.holds(L.kids.in(ns, TP.texts(files, pack)), hash) : Bool}

def reads_at(hit, ls, ns, files, h, t, pack, hash, at, locked, more):
  match hit:
    case True{}:
      %Str.string_eq_true(h, pack, at)
        : {L.seen.holds(TP.tidy(ls, L.kids.in(ns, TP.texts(files, h))), hash)
          == L.seen.holds(L.kids.in(ns, TP.texts(files, _)), hash) : Bool}
      Laws.tree_order_keeps(ls, L.kids.in(ns, TP.texts(files, h)), hash)
    case False{}:
      more(locked)

def Laws.tree_reads_imports(ls, ns, files, hs, pack, locked, hash):
  match hs:
    case []:
      Eq.bit.absurd(&2, {L.seen.holds(Walk.kids.of(TP.graph(ls, ns, files, []), pack), hash)
        == L.seen.holds(L.kids.in(ns, TP.texts(files, pack)), hash) : Bool}, locked)
    case +h <> +t:
      reads_at(String.eq(h, pack), ls, ns, files, h, t, pack, hash, {==}, locked,
        e => Laws.tree_reads_imports(ls, ns, files, t, pack, e, hash))

# ---------------------------------------------------------------------------
# the files read

# LAW: a file asked for still is with more after it
law asked_left:
  for qs: List<&2, TW.Ask>
  for +more: List<&2, TW.Ask>
  for +hash: String
  for +at: String
  for e: {Laws.asked(qs, hash, at) == True{} : Bool}
  {Laws.asked(List.append(&2, TW.Ask, qs, more), hash, at) == True{} : Bool}

def asked_left(qs, more, hash, at, e):
  match qs:
    case []:
      Eq.bit.absurd(&2, {Laws.asked(more, hash, at) == True{} : Bool}, e)
    case TW.Ask{+h, +a} <> +t:
      +head = Bool.and(String.eq(h, hash), String.eq(a, at))
      +rest = Laws.asked(List.append(&2, TW.Ask, t, more), hash, at)
      Reach.or_both(head, Laws.asked(t, hash, at), Bool.or(head, rest),
        a => Reach.or_l(head, rest, a),
        b => Reach.or_r(head, rest, asked_left(t, more, hash, at, b)), e)

# LAW: and with more ahead of it
law asked_right:
  for qs: List<&2, TW.Ask>
  for +more: List<&2, TW.Ask>
  for +hash: String
  for +at: String
  for +e: {Laws.asked(more, hash, at) == True{} : Bool}
  {Laws.asked(List.append(&2, TW.Ask, qs, more), hash, at) == True{} : Bool}

def asked_right(qs, more, hash, at, e):
  match qs:
    case []:
      e
    case TW.Ask{+h, +a} <> +t:
      Reach.or_r(Bool.and(String.eq(h, hash), String.eq(a, at)),
        Laws.asked(List.append(&2, TW.Ask, t, more), hash, at), asked_right(t, more, hash, at, e))

# LAW: a file ahead of the rest or left out leaves the rest asked for
law ask_put_rest:
  for bend: Bool
  for +mine: String
  for +a: String
  for +rest: List<&2, TW.Ask>
  for +hash: String
  for +at: String
  for +e: {Laws.asked(rest, hash, at) == True{} : Bool}
  {Laws.asked(TP.ask.put(bend, mine, a, rest), hash, at) == True{} : Bool}

def ask_put_rest(bend, mine, a, rest, hash, at, e):
  match bend:
    case True{}:
      Reach.or_r(Bool.and(String.eq(mine, hash), String.eq(a, at)), Laws.asked(rest, hash, at), e)
    case False{}:
      e

# LAW: a `.bend` file is asked for
law ask_put_mine:
  for +hash: String
  for +a: String
  for +rest: List<&2, TW.Ask>
  for +at: String
  for +bend: {String.ends_with(at, ".bend") == True{} : Bool}
  for +same: {at == a : String}
  {Laws.asked(TP.ask.put(String.ends_with(a, ".bend"), hash, a, rest), hash, at) == True{} : Bool}

def ask_put_mine(hash, a, rest, at, bend, same):
  %same : {Laws.asked(TP.ask.put(String.ends_with(_, ".bend"), hash, _, rest), hash, at) == True{} : Bool}
  %Equal.sym(Bool, String.ends_with(at, ".bend"), True{}, bend)
    : {Laws.asked(TP.ask.put(_, hash, at, rest), hash, at) == True{} : Bool}
  Reach.or_l(Bool.and(String.eq(hash, hash), String.eq(at, at)), Laws.asked(rest, hash, at),
    and_both(String.eq(hash, hash), String.eq(at, at), Eq.string_eq_self(hash), Eq.string_eq_self(at)))

# LAW: every `.bend` file of a package is asked for
law asks_pack:
  for fs: List<&2, K.Item>
  for +hash: String
  for +at: String
  for +bend: {String.ends_with(at, ".bend") == True{} : Bool}
  for e: {Laws.has.file(fs, at) == True{} : Bool}
  {Laws.asked(TP.asks.pack(hash, fs), hash, at) == True{} : Bool}

def asks_pack(fs, hash, at, bend, e):
  match fs:
    case []:
      Eq.bit.absurd(&2, {Laws.asked(TP.asks.pack(hash, []), hash, at) == True{} : Bool}, e)
    case +h <> +t:
      +a = K.file.at(h)
      +rest = TP.asks.pack(hash, t)
      +goal = Laws.asked(TP.ask.put(String.ends_with(a, ".bend"), hash, a, rest), hash, at)
      Reach.or_both(String.eq(a, at), Laws.has.file(t, at), goal,
        x => ask_put_mine(hash, a, rest, at, bend, Equal.sym(String, a, at, Str.string_eq_true(a, at, x))),
        y => ask_put_rest(String.ends_with(a, ".bend"), hash, a, rest, hash, at,
          asks_pack(t, hash, at, bend, y)), e)

# LAW: so is every `.bend` file of the package at hand
law asks_mine:
  for +mine: String
  for +fs: List<&2, K.Item>
  for +hash: String
  for +at: String
  for +bend: {String.ends_with(at, ".bend") == True{} : Bool}
  for +e: {Bool.and(String.eq(mine, hash), Laws.has.file(fs, at)) == True{} : Bool}
  {Laws.asked(TP.asks.pack(mine, fs), hash, at) == True{} : Bool}

def asks_mine(mine, fs, hash, at, bend, e):
  %Str.string_eq_true(mine, hash, and_l(String.eq(mine, hash), Laws.has.file(fs, at), e))
    : {Laws.asked(TP.asks.pack(mine, fs), _, at) == True{} : Bool}
  asks_pack(fs, mine, at, bend, and_r(String.eq(mine, hash), Laws.has.file(fs, at), e))

# LAW: every `.bend` file of every package is asked for
law asks_every:
  for ps: List<&2, L.Pack>
  for +hash: String
  for +at: String
  for +bend: {String.ends_with(at, ".bend") == True{} : Bool}
  for named: {Laws.names.file(ps, hash, at) == True{} : Bool}
  {Laws.asked(TP.asks.packs(ps), hash, at) == True{} : Bool}

def asks_every(ps, hash, at, bend, named):
  match ps:
    case []:
      Eq.bit.absurd(&2, {Laws.asked(TP.asks.packs([]), hash, at) == True{} : Bool}, named)
    case L.Pack{+h, _src, +fs} <> +t:
      +own = Bool.and(String.eq(h, hash), Laws.has.file(fs, at))
      +mine = TP.asks.pack(h, fs)
      +rest = TP.asks.packs(t)
      Reach.or_both(own, Laws.names.file(t, hash, at),
        Laws.asked(List.append(&2, TW.Ask, mine, rest), hash, at),
        a => asked_left(mine, rest, hash, at, asks_mine(h, fs, hash, at, bend, a)),
        b => asked_right(mine, rest, hash, at, asks_every(t, hash, at, bend, b)), named)

def Laws.tree_reads_every_file(lock, hash, at, bend, named):
  asks_every(L.packs(T.sects(T.parse(lock))), hash, at, bend, named)
