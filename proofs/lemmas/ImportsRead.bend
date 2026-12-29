# an import in one file of a package is in what is read of all of them
import Base
import ../../src/check/eq.bend as Eq
import ../../src/check/str.bend as Str
import ../../src/pkg/pkg.bend as K
import ../../src/lock/lock.bend as L
import ./WalkReach.bend as R

# LAW: a string a list holds is its head, or is held by its tail: so what is
# true of the head and of whatever the tail holds is true of it. Here, that
# a list made of parts, one for each string, holds what one part holds.
law in_part:
  for hit: Bool
  for +part: List<&2, String>
  for +rest: List<&2, String>
  for +x: String
  for here: {hit == True{} : Bool} -> {L.seen.holds(part, x) == True{} : Bool}
  for there: {hit == False{} : Bool} -> {L.seen.holds(rest, x) == True{} : Bool}
  {L.seen.holds(List.append(&2, String, part, rest), x) == True{} : Bool}

def in_part(hit, part, rest, x, here, there):
  match hit:
    case True{}:
      R.holds_left(part, rest, x, here({==}))
    case False{}:
      R.holds_right(part, rest, x, there({==}))

# LAW: a list that holds a string its head is not has it in its tail
law in_tail:
  for hit: Bool
  for +t: List<&2, String>
  for +x: String
  for no: {hit == False{} : Bool}
  for e: {L.any.step(hit, _u => L.seen.holds(t, x)) == True{} : Bool}
  {L.seen.holds(t, x) == True{} : Bool}

def in_tail(hit, t, x, no, e):
  match hit:
    case True{}:
      Eq.bit.absurd2(&2, {L.seen.holds(t, x) == True{} : Bool}, no)
    case False{}:
      e

# LAW: an import in one file's header is in the imports of all the files
law imports_hold:
  for before: List<&2, String>
  for +src: String
  for +after: List<&2, String>
  for +spec: String
  for +e: {L.seen.holds(K.header(src), spec) == True{} : Bool}
  {L.seen.holds(L.imports(List.append(&2, String, before, src <> after)), spec) == True{} : Bool}

def imports_hold(before, src, after, spec, e):
  match before:
    case []:
      R.holds_left(K.header(src), L.imports(after), spec, e)
    case +h <> +t:
      R.holds_right(K.header(h), L.imports(List.append(&2, String, t, src <> after)), spec,
        imports_hold(t, src, after, spec, e))

# LAW: an import of a package by hash puts that hash among the packages
law spec_put_holds:
  for +spec: String
  for hub: {K.is_hub(spec) == True{} : Bool}
  {L.seen.holds(L.spec.put(spec), L.spec.hash(spec)) == True{} : Bool}

def spec_put_holds(spec, hub):
  %Equal.sym(Bool, K.is_hub(spec), True{}, hub)
    : {L.seen.holds(Bool.pick(List<&2, String>, _, [L.spec.hash(spec)], []), L.spec.hash(spec)) == True{}
      : Bool}
  R.holds_head(L.spec.hash(spec), [])

# LAW: every import by hash of a list is among the packages it names
law specs_hold:
  for ms: List<&2, String>
  for +spec: String
  for +e: {L.seen.holds(ms, spec) == True{} : Bool}
  for +hub: {K.is_hub(spec) == True{} : Bool}
  {L.seen.holds(L.specs(ms), L.spec.hash(spec)) == True{} : Bool}

def specs_hold(ms, spec, e, hub):
  match ms:
    case []:
      Eq.bit.absurd(&2, {L.seen.holds(L.specs([]), L.spec.hash(spec)) == True{} : Bool}, e)
    case +h <> +t:
      in_part(String.eq(h, spec), L.spec.put(h), L.specs(t), L.spec.hash(spec),
        y => (%Equal.sym(String, h, spec, Str.string_eq_true(h, spec, y))
          : {L.seen.holds(L.spec.put(_), L.spec.hash(spec)) == True{} : Bool}
          spec_put_holds(spec, hub)),
        n => specs_hold(t, spec, in_tail(String.eq(h, spec), t, spec, n, e), hub))

# LAW: an import by name puts that name among the names
law named_put_holds:
  for +spec: String
  for named: {String.is_empty(K.named.of(spec)) == False{} : Bool}
  {L.seen.holds(L.named.put(spec), K.named.of(spec)) == True{} : Bool}

def named_put_holds(spec, named):
  %Equal.sym(Bool, String.is_empty(K.named.of(spec)), False{}, named)
    : {L.seen.holds(Bool.pick(List<&2, String>, _, [], [K.named.of(spec)]), K.named.of(spec)) == True{}
      : Bool}
  R.holds_head(K.named.of(spec), [])

# LAW: every import by name of a list is among the names it names
law named_hold:
  for ms: List<&2, String>
  for +spec: String
  for +e: {L.seen.holds(ms, spec) == True{} : Bool}
  for +named: {String.is_empty(K.named.of(spec)) == False{} : Bool}
  {L.seen.holds(L.named(ms), K.named.of(spec)) == True{} : Bool}

def named_hold(ms, spec, e, named):
  match ms:
    case []:
      Eq.bit.absurd(&2, {L.seen.holds(L.named([]), K.named.of(spec)) == True{} : Bool}, e)
    case +h <> +t:
      in_part(String.eq(h, spec), L.named.put(h), L.named(t), K.named.of(spec),
        y => (%Equal.sym(String, h, spec, Str.string_eq_true(h, spec, y))
          : {L.seen.holds(L.named.put(_), K.named.of(spec)) == True{} : Bool}
          named_put_holds(spec, named)),
        n => named_hold(t, spec, in_tail(String.eq(h, spec), t, spec, n, e), named))

# LAW: a hash that is there is among the hashes
law name_put_holds:
  for +hash: String
  for known: {String.is_empty(hash) == False{} : Bool}
  {L.seen.holds(L.name.put(hash), hash) == True{} : Bool}

def name_put_holds(hash, known):
  %Equal.sym(Bool, String.is_empty(hash), False{}, known)
    : {L.seen.holds(Bool.pick(List<&2, String>, _, [], [hash]), hash) == True{} : Bool}
  R.holds_head(hash, [])

# LAW: the hash a table gives any name of a list is among the hashes it gives
# the list
law hashes_hold:
  for nvs: List<&2, String>
  for +ns: List<&2, L.Name>
  for +nv: String
  for +e: {L.seen.holds(nvs, nv) == True{} : Bool}
  for +known: {String.is_empty(L.name.find(ns, nv)) == False{} : Bool}
  {L.seen.holds(L.name.hashes(ns, nvs), L.name.find(ns, nv)) == True{} : Bool}

def hashes_hold(nvs, ns, nv, e, known):
  match nvs:
    case []:
      Eq.bit.absurd(&2, {L.seen.holds(L.name.hashes(ns, []), L.name.find(ns, nv)) == True{} : Bool}, e)
    case +h <> +t:
      in_part(String.eq(h, nv), L.name.put(L.name.find(ns, h)), L.name.hashes(ns, t), L.name.find(ns, nv),
        y => (%Equal.sym(String, h, nv, Str.string_eq_true(h, nv, y))
          : {L.seen.holds(L.name.put(L.name.find(ns, _)), L.name.find(ns, nv)) == True{} : Bool}
          name_put_holds(L.name.find(ns, nv), known)),
        n => hashes_hold(t, ns, nv, in_tail(String.eq(h, nv), t, nv, n, e), known))
