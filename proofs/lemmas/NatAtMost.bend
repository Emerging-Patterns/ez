# sums of numbers in another order, and what is at most a sum
import Base
import ../../src/check/eq.bend as Eq

# LAW: a number at most another is at most one more than it
law le_up:
  for a: Nat
  for b: Nat
  for e: {Nat.is_le(a, b) == True{} : Bool}
  {Nat.is_le(a, 1n+b) == True{} : Bool}

def le_up(a, b, e):
  match a b:
    case 0n _:
      {==}
    case 1n+p 0n:
      Eq.bit.absurd(&2, {Nat.is_le(1n+p, 1n+0n) == True{} : Bool}, e)
    case 1n+ +p 1n+ +q:
      le_up(p, q, e)

# LAW: and at most any sum it is the right of
law le_more:
  for k: Nat
  for +a: Nat
  for +b: Nat
  for +e: {Nat.is_le(a, b) == True{} : Bool}
  {Nat.is_le(a, Nat.add(k, b)) == True{} : Bool}

def le_more(k, a, b, e):
  match k:
    case 0n:
      e
    case 1n+ +p:
      le_up(a, Nat.add(p, b), le_more(p, a, b, e))

# LAW: at most what is at most a number is at most that number
law le_trans:
  for a: Nat
  for b: Nat
  for c: Nat
  for ab: {Nat.is_le(a, b) == True{} : Bool}
  for bc: {Nat.is_le(b, c) == True{} : Bool}
  {Nat.is_le(a, c) == True{} : Bool}

def le_trans(a, b, c, ab, bc):
  match a b c:
    case 0n 0n 0n:
      {==}
    case 0n 0n 1n+_r:
      {==}
    case 0n 1n+_q 0n:
      {==}
    case 0n 1n+_q 1n+_r:
      {==}
    case 1n+p 0n +c:
      Eq.bit.absurd(&2, {Nat.is_le(1n+p, c) == True{} : Bool}, ab)
    case 1n+p 1n+q 0n:
      Eq.bit.absurd(&2, {Nat.is_le(1n+p, 0n) == True{} : Bool}, bc)
    case 1n+ +p 1n+ +q 1n+ +r:
      le_trans(p, q, r, ab, bc)

# LAW: the same number ahead of both sides changes nothing
law le_add:
  for k: Nat
  for +a: Nat
  for +b: Nat
  for +e: {Nat.is_le(a, b) == True{} : Bool}
  {Nat.is_le(Nat.add(k, a), Nat.add(k, b)) == True{} : Bool}

def le_add(k, a, b, e):
  match k:
    case 0n:
      e
    case 1n+ +p:
      le_add(p, a, b, e)

# LAW: one more on the right of a sum is one more
law add_up:
  for a: Nat
  for +b: Nat
  {Nat.add(a, 1n+b) == 1n+Nat.add(a, b) : Nat}

def add_up(a, b):
  match a:
    case 0n:
      {==}
    case 1n+ +p:
      Equal.cong(Nat, Nat, x => 1n+x, Nat.add(p, 1n+b), 1n+Nat.add(p, b), add_up(p, b))

# LAW: the first two of three numbers added in the other order
law add_swap:
  for a: Nat
  for +b: Nat
  for +c: Nat
  {Nat.add(a, Nat.add(b, c)) == Nat.add(b, Nat.add(a, c)) : Nat}

def add_swap(a, b, c):
  match a:
    case 0n:
      {==}
    case 1n+ +p:
      Equal.trans(Nat, 1n+Nat.add(p, Nat.add(b, c)), 1n+Nat.add(b, Nat.add(p, c)),
        Nat.add(b, 1n+Nat.add(p, c)),
        Equal.cong(Nat, Nat, x => 1n+x, Nat.add(p, Nat.add(b, c)), Nat.add(b, Nat.add(p, c)),
          add_swap(p, b, c)),
        Equal.sym(Nat, Nat.add(b, 1n+Nat.add(p, c)), 1n+Nat.add(b, Nat.add(p, c)),
          add_up(b, Nat.add(p, c))))

# LAW: a sum of three is the first and the sum of the others
law add_assoc:
  for a: Nat
  for +b: Nat
  for +c: Nat
  {Nat.add(Nat.add(a, b), c) == Nat.add(a, Nat.add(b, c)) : Nat}

def add_assoc(a, b, c):
  match a:
    case 0n:
      {==}
    case 1n+ +p:
      Equal.cong(Nat, Nat, x => 1n+x, Nat.add(Nat.add(p, b), c), Nat.add(p, Nat.add(b, c)),
        add_assoc(p, b, c))
