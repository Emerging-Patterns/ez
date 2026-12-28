# what `ez tree`'s walk leaves to lay out, and that its fuel is enough for it
import Base
import ../../src/check/eq.bend as Eq
import ../../src/check/str.bend as Str
import ../../src/lock/lock.bend as L
import ../../src/tree/walk.bend as Walk
import ./NatAtMost.bend as Nats
import ./WalkReach.bend as Reach

# how many imports the packages with no row yet hold between them. Proof
# vocabulary.
def left(gs: List<&2, Walk.Node>, +seen: List<&2, String>) -> Nat:
  match gs:
    case []:
      0n
    case Walk.Node{+h, ks} <> t:
      Nat.add(List.length(&2, String, Walk.fresh(L.seen.holds(seen, h), ks)), left(t, seen))

# how many rows a walk may still lay out. Proof vocabulary.
def need(todo: List<&2, Walk.Item>, +seen: List<&2, String>, +gs: List<&2, Walk.Node>) -> Nat:
  Nat.add(List.length(&2, Walk.Item, todo), left(gs, seen))

# LAW: one package more with a row leaves no more of a package's imports
law fresh_less:
  for hit: Bool
  for met: Bool
  for +ks: List<&2, String>
  for +a: Nat
  for +b: Nat
  for +e: {Nat.is_le(a, b) == True{} : Bool}
  {Nat.is_le(Nat.add(List.length(&2, String, Walk.fresh(L.any.step(hit, _u => met), ks)), a),
    Nat.add(List.length(&2, String, Walk.fresh(met, ks)), b)) == True{} : Bool}

def fresh_less(hit, met, ks, a, b, e):
  match hit met:
    case True{} True{}:
      e
    case True{} False{}:
      Nats.le_more(List.length(&2, String, ks), a, b, e)
    case False{} True{}:
      e
    case False{} False{}:
      Nats.le_add(List.length(&2, String, ks), a, b, e)

# LAW: nor of all of them
law left_less:
  for gs: List<&2, Walk.Node>
  for +seen: List<&2, String>
  for +h: String
  {Nat.is_le(left(gs, h <> seen), left(gs, seen)) == True{} : Bool}

def left_less(gs, seen, h):
  match gs:
    case []:
      {==}
    case Walk.Node{+n, +ks} <> +t:
      fresh_less(String.eq(h, n), L.seen.holds(seen, n), ks, left(t, h <> seen), left(t, seen),
        left_less(t, seen, h))

# LAW: a package with its first row leaves fewer by its own imports: its node
# is the one looked up, or one further on
law spent_at:
  for hit: Bool
  for +n: String
  for +ks: List<&2, String>
  for +t: List<&2, Walk.Node>
  for +seen: List<&2, String>
  for +h: String
  for +at: {String.eq(n, h) == hit : Bool}
  for +new: {L.seen.holds(seen, h) == False{} : Bool}
  for +ih: {Nat.is_le(Nat.add(List.length(&2, String, Walk.kids.of(t, h)), left(t, h <> seen)),
    left(t, seen)) == True{} : Bool}
  {Nat.is_le(Nat.add(List.length(&2, String, Walk.kids.at(hit, ks, Walk.kids.of(t, h))),
    left(Walk.Node{n, ks} <> t, h <> seen)), left(Walk.Node{n, ks} <> t, seen)) == True{} : Bool}

def spent_at(hit, n, ks, t, seen, h, at, new, ih):
  match hit:
    case True{}:
      +len = List.length(&2, String, ks)
      %Equal.sym(String, n, h, Str.string_eq_true(n, h, at))
        : {Nat.is_le(Nat.add(len, left(Walk.Node{_, ks} <> t, h <> seen)),
          left(Walk.Node{_, ks} <> t, seen)) == True{} : Bool}
      %Equal.sym(Bool, String.eq(h, h), True{}, Eq.string_eq_self(h))
        : {Nat.is_le(Nat.add(len, Nat.add(
          List.length(&2, String, Walk.fresh(L.any.step(_, _u => L.seen.holds(seen, h)), ks)),
          left(t, h <> seen))),
          Nat.add(List.length(&2, String, Walk.fresh(L.seen.holds(seen, h), ks)), left(t, seen)))
          == True{} : Bool}
      %Equal.sym(Bool, L.seen.holds(seen, h), False{}, new)
        : {Nat.is_le(Nat.add(len, left(t, h <> seen)),
          Nat.add(List.length(&2, String, Walk.fresh(_, ks)), left(t, seen))) == True{} : Bool}
      Nats.le_add(len, left(t, h <> seen), left(t, seen), left_less(t, seen, h))
    case False{}:
      +own = List.length(&2, String, Walk.kids.of(t, h))
      +now = List.length(&2, String, Walk.fresh(L.any.step(String.eq(h, n), _u => L.seen.holds(seen, n)), ks))
      %Equal.sym(Nat, Nat.add(own, Nat.add(now, left(t, h <> seen))),
        Nat.add(now, Nat.add(own, left(t, h <> seen))), Nats.add_swap(own, now, left(t, h <> seen)))
        : {Nat.is_le(_, Nat.add(List.length(&2, String, Walk.fresh(L.seen.holds(seen, n), ks)),
          left(t, seen))) == True{} : Bool}
      fresh_less(String.eq(h, n), L.seen.holds(seen, n), ks, Nat.add(own, left(t, h <> seen)),
        left(t, seen), ih)

# LAW: a package with its first row leaves fewer by its own imports
law spent:
  for gs: List<&2, Walk.Node>
  for +seen: List<&2, String>
  for +h: String
  for +new: {L.seen.holds(seen, h) == False{} : Bool}
  {Nat.is_le(Nat.add(List.length(&2, String, Walk.kids.of(gs, h)), left(gs, h <> seen)),
    left(gs, seen)) == True{} : Bool}

def spent(gs, seen, h, new):
  match gs:
    case []:
      {==}
    case Walk.Node{+n, +ks} <> +t:
      spent_at(String.eq(n, h), n, ks, t, seen, h, {==}, new, spent(t, seen, h, new))

# LAW: a package's row, whether or not it is its first, leaves fewer by what
# is laid out under it
law spent_met:
  for met: Bool
  for +gs: List<&2, Walk.Node>
  for +seen: List<&2, String>
  for +h: String
  for +at: {L.seen.holds(seen, h) == met : Bool}
  {Nat.is_le(Nat.add(List.length(&2, String, Walk.fresh(met, Walk.kids.of(gs, h))), left(gs, h <> seen)),
    left(gs, seen)) == True{} : Bool}

def spent_met(met, gs, seen, h, at):
  match met:
    case True{}:
      left_less(gs, seen, h)
    case False{}:
      spent(gs, seen, h, at)

# LAW: as many rows are laid out under a package as it has imports, ahead of
# those that were left
law items_length:
  for ks: List<&2, String>
  for +up: String
  for +stem: String
  for +t: List<&2, Walk.Item>
  {List.length(&2, Walk.Item, List.append(&2, Walk.Item, Walk.items(up, stem, ks), t))
    == Nat.add(List.length(&2, String, ks), List.length(&2, Walk.Item, t)) : Nat}

def items_length(ks, up, stem, t):
  match ks:
    case []:
      {==}
    case +h <> +r:
      Equal.cong(Nat, Nat, x => 1n+x,
        List.length(&2, Walk.Item, List.append(&2, Walk.Item, Walk.items(up, stem, r), t)),
        Nat.add(List.length(&2, String, r), List.length(&2, Walk.Item, t)),
        items_length(r, up, stem, t))

# LAW: so one row laid out takes one from what is needed, and the fuel that
# was enough before it is enough after it
law need_step:
  for +f: Nat
  for +t: List<&2, Walk.Item>
  for +seen: List<&2, String>
  for +gs: List<&2, Walk.Node>
  for +h: String
  for +stem: String
  for +enough: {Nat.is_le(need(t, seen, gs), f) == True{} : Bool}
  {Nat.is_le(need(List.append(&2, Walk.Item,
    Walk.items(h, stem, Walk.fresh(L.seen.holds(seen, h), Walk.kids.of(gs, h))), t), h <> seen, gs), f)
    == True{} : Bool}

def need_step(f, t, seen, gs, h, stem, enough):
  +ks = Walk.fresh(L.seen.holds(seen, h), Walk.kids.of(gs, h))
  +own = List.length(&2, String, ks)
  +rest = List.length(&2, Walk.Item, t)
  +after = left(gs, h <> seen)
  %Equal.sym(Nat, List.length(&2, Walk.Item, List.append(&2, Walk.Item, Walk.items(h, stem, ks), t)),
    Nat.add(own, rest), items_length(ks, h, stem, t))
    : {Nat.is_le(Nat.add(_, after), f) == True{} : Bool}
  %Equal.sym(Nat, Nat.add(Nat.add(own, rest), after), Nat.add(own, Nat.add(rest, after)),
    Nats.add_assoc(own, rest, after))
    : {Nat.is_le(_, f) == True{} : Bool}
  %Equal.sym(Nat, Nat.add(own, Nat.add(rest, after)), Nat.add(rest, Nat.add(own, after)),
    Nats.add_swap(own, rest, after))
    : {Nat.is_le(_, f) == True{} : Bool}
  Nats.le_trans(Nat.add(rest, Nat.add(own, after)), Nat.add(rest, left(gs, seen)), f,
    Nats.le_add(rest, Nat.add(own, after), left(gs, seen),
      spent_met(L.seen.holds(seen, h), gs, seen, h, {==})), enough)
