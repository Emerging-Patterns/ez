# What `Rend.put` is, for the proofs that follow a dependency added: putting
# one twice is putting it once, and the lookup of its name finds it.
import Base
import ../../src/check/eq.bend as Eq
import ../../src/ledger/manifest.bend as M
import ../../src/ledger/render.bend as Rend
import ./PlanEffectFacts.bend as F
import ../../laws/LedgerRemoveIdempotent.bend as L10

# LAW: a dependency put again changes nothing
law put_idem:
  for +ds: List<&2, M.Dep>
  for +d: M.Dep
  {Rend.put(Rend.put(ds, d), d) == Rend.put(ds, d) : List<&2, M.Dep>}

# one step, by whether the first has the name
def put_idem.arm(
  +h: M.Dep,
  +t: List<&2, M.Dep>,
  +d: M.Dep,
  b: Bool,
  +eb: {String.eq(M.dep.name(h), M.dep.name(d)) == b : Bool},
  +ih: {Rend.put(Rend.put(t, d), d) == Rend.put(t, d) : List<&2, M.Dep>}
) -> {Rend.put(Rend.put.at(b, h, d, Rend.without(t, M.dep.name(d)), Rend.put(t, d)), d)
  == Rend.put.at(b, h, d, Rend.without(t, M.dep.name(d)), Rend.put(t, d)) : List<&2, M.Dep>}:
  match b:
    case True{}:
      +rest : List<&2, M.Dep> = Rend.without(t, M.dep.name(d))
      %Equal.sym(Bool, String.eq(M.dep.name(d), M.dep.name(d)), True{}, Eq.string_eq_self(M.dep.name(d)))
        : {Rend.put.at(_, d, d, Rend.without(rest, M.dep.name(d)), Rend.put(rest, d)) == d <> rest : List<&2, M.Dep>}
      Equal.cong(List<&2, M.Dep>, List<&2, M.Dep>, y => d <> y, Rend.without(rest, M.dep.name(d)), rest,
        L10.without_idem(t, M.dep.name(d)))
    case False{}:
      +next : List<&2, M.Dep> = Rend.put(t, d)
      %Equal.sym(Bool, String.eq(M.dep.name(h), M.dep.name(d)), False{}, eb)
        : {Rend.put.at(_, h, d, Rend.without(next, M.dep.name(d)), Rend.put(next, d)) == h <> next : List<&2, M.Dep>}
      Equal.cong(List<&2, M.Dep>, List<&2, M.Dep>, y => h <> y, Rend.put(next, d), next, ih)

def put_idem(ds, d):
  match ds:
    case []:
      %Equal.sym(Bool, String.eq(M.dep.name(d), M.dep.name(d)), True{}, Eq.string_eq_self(M.dep.name(d)))
        : {Rend.put.at(_, d, d, [], [d]) == [d] : List<&2, M.Dep>}
      {==}
    case +h <> +t:
      put_idem.arm(h, t, d, String.eq(M.dep.name(h), M.dep.name(d)), {==}, put_idem(t, d))

# LAW: the lookup of a name finds the dependency put under it
law put_find:
  for +ds: List<&2, M.Dep>
  for +n: String
  for +h: String
  for +e: String
  for +s: M.Source
  {M.find(Rend.put(ds, M.Dep{n, h, e, s}), n) == M.Dep{n, h, e, s} : M.Dep}

# a dependency of this name in front is the one found
def found(
  x: M.Dep,
  +rest: List<&2, M.Dep>,
  +n: String,
  +self: {String.eq(n, n) == True{} : Bool},
  +name: {M.dep.name(x) == n : String}
) -> {M.find(x <> rest, n) == x : M.Dep}:
  match x:
    case M.Dep{+xn, xh, xe, xs}:
      %Equal.sym(String, xn, n, name) : {M.find.pick(String.eq(_, n), M.Dep{xn, xh, xe, xs}, M.find(rest, n))
        == M.Dep{xn, xh, xe, xs} : M.Dep}
      %Equal.sym(Bool, String.eq(n, n), True{}, self)
        : {M.find.pick(_, M.Dep{xn, xh, xe, xs}, M.find(rest, n)) == M.Dep{xn, xh, xe, xs} : M.Dep}
      {==}

# a dependency of another name in front is passed by
def passed(
  first: M.Dep,
  +rest: List<&2, M.Dep>,
  +x: M.Dep,
  +n: String,
  +eb: {String.eq(M.dep.name(first), n) == False{} : Bool},
  +ih: {M.find(rest, n) == x : M.Dep}
) -> {M.find(first <> rest, n) == x : M.Dep}:
  match first:
    case M.Dep{+fn, fh, fe, fs}:
      %Equal.sym(Bool, String.eq(fn, n), False{}, eb)
        : {M.find.pick(_, M.Dep{fn, fh, fe, fs}, M.find(rest, n)) == x : M.Dep}
      ih

# one step, by whether the first has the name
def put_find.arm(
  +first: M.Dep,
  +t: List<&2, M.Dep>,
  +x: M.Dep,
  +n: String,
  b: Bool,
  +eb: {String.eq(M.dep.name(first), n) == b : Bool},
  +self: {String.eq(n, n) == True{} : Bool},
  +ih: {M.find(Rend.put(t, x), n) == x : M.Dep},
  +name: {M.dep.name(x) == n : String}
) -> {M.find(Rend.put.at(b, first, x, Rend.without(t, M.dep.name(x)), Rend.put(t, x)), n) == x : M.Dep}:
  match b:
    case True{}:
      +rest : List<&2, M.Dep> = Rend.without(t, M.dep.name(x))
      found(x, rest, n, self, name)
    case False{}:
      passed(first, Rend.put(t, x), x, n, eb, ih)

def put_find(ds, n, h, e, s):
  match ds:
    case []:
      found(M.Dep{n, h, e, s}, [], n, Eq.string_eq_self(n), {==})
    case +first <> +t:
      put_find.arm(first, t, M.Dep{n, h, e, s}, n, String.eq(M.dep.name(first), n), {==}, Eq.string_eq_self(n),
        put_find(t, n, h, e, s), {==})
