# Proofs for laws/DependencyKeepsItsPlace.bend.
import Base
import ../src/check/eq.bend as Eq
import ../src/check/str.bend as Str
import ../src/ledger/manifest.bend as M
import ../src/ledger/render.bend as Rend
import ../src/ws/shared.bend as Sh
import ../src/ws/folded.bend as Fold
import ../src/ws/joint.bend as J
import ../laws/DependencyKeepsItsPlace.bend as Laws

# the first of such a list has another name
def other(
  +h: M.Dep,
  +t: List<&2, M.Dep>,
  +name: String,
  +e: {Laws.absent(h <> t, name) == True{} : Bool}
) -> {String.eq(M.dep.name(h), name) == False{} : Bool}:
  Eq.not.true(String.eq(M.dep.name(h), name),
    Eq.and.left(Bool.not(String.eq(M.dep.name(h), name)), Laws.absent(t, name), e))

# and nor does the rest hold it
def rest(
  +h: M.Dep,
  +t: List<&2, M.Dep>,
  +name: String,
  +e: {Laws.absent(h <> t, name) == True{} : Bool}
) -> {Laws.absent(t, name) == True{} : Bool}:
  Eq.and.right(Bool.not(String.eq(M.dep.name(h), name)), Laws.absent(t, name), e)

# a name that stands nowhere is dropped from nowhere
def without_absent(
  ds: List<&2, M.Dep>,
  +name: String,
  +e: {Laws.absent(ds, name) == True{} : Bool}
) -> {Rend.without(ds, name) == ds : List<&2, M.Dep>}:
  match ds:
    case []:
      {==}
    case +h <> +t:
      %Equal.sym(Bool, String.eq(M.dep.name(h), name), False{}, other(h, t, name, e))
        : {Rend.without.put(_, h, Rend.without(t, name)) == h <> t : List<&2, M.Dep>}
      Equal.cong(List<&2, M.Dep>, List<&2, M.Dep>, y => h <> y, Rend.without(t, name), t,
        without_absent(t, name, rest(h, t, name, e)))

# in the place of the one of its name
def put_there(
  before: List<&2, M.Dep>,
  +there: M.Dep,
  +behind: List<&2, M.Dep>,
  +d: M.Dep,
  +same: {String.eq(M.dep.name(there), M.dep.name(d)) == True{} : Bool},
  +ahead: {Laws.absent(before, M.dep.name(d)) == True{} : Bool},
  +after: {Laws.absent(behind, M.dep.name(d)) == True{} : Bool}
) -> {Rend.put(List.append(&2, M.Dep, before, there <> behind), d)
  == List.append(&2, M.Dep, before, d <> behind) : List<&2, M.Dep>}:
  match before:
    case []:
      %Equal.sym(Bool, String.eq(M.dep.name(there), M.dep.name(d)), True{}, same)
        : {Rend.put.at(_, there, d, Rend.without(behind, M.dep.name(d)), Rend.put(behind, d)) == d <> behind
          : List<&2, M.Dep>}
      Equal.cong(List<&2, M.Dep>, List<&2, M.Dep>, y => d <> y, Rend.without(behind, M.dep.name(d)), behind,
        without_absent(behind, M.dep.name(d), after))
    case +h <> +t:
      +all : List<&2, M.Dep> = List.append(&2, M.Dep, t, there <> behind)
      %Equal.sym(Bool, String.eq(M.dep.name(h), M.dep.name(d)), False{}, other(h, t, M.dep.name(d), ahead))
        : {Rend.put.at(_, h, d, Rend.without(all, M.dep.name(d)), Rend.put(all, d))
          == h <> List.append(&2, M.Dep, t, d <> behind) : List<&2, M.Dep>}
      Equal.cong(List<&2, M.Dep>, List<&2, M.Dep>, y => h <> y, Rend.put(all, d),
        List.append(&2, M.Dep, t, d <> behind),
        put_there(t, there, behind, d, same, rest(h, t, M.dep.name(d), ahead), after))

def Laws.a_dependency_there_keeps_its_place(n, e, b, h, pa, pv, before, there, behind, ts, d, same, ahead, after):
  Equal.cong(List<&2, M.Dep>, M.Manifest, y => M.Manifest{n, e, b, h, pa, pv, y, ts},
    Rend.put(List.append(&2, M.Dep, before, there <> behind), d), List.append(&2, M.Dep, before, d <> behind),
    put_there(before, there, behind, d, same, ahead, after))

# after them all, when none has its name
def put_new(
  ds: List<&2, M.Dep>,
  +d: M.Dep,
  +new: {Laws.absent(ds, M.dep.name(d)) == True{} : Bool}
) -> {Rend.put(ds, d) == List.append(&2, M.Dep, ds, [d]) : List<&2, M.Dep>}:
  match ds:
    case []:
      {==}
    case +h <> +t:
      %Equal.sym(Bool, String.eq(M.dep.name(h), M.dep.name(d)), False{}, other(h, t, M.dep.name(d), new))
        : {Rend.put.at(_, h, d, Rend.without(t, M.dep.name(d)), Rend.put(t, d)) == h <> List.append(&2, M.Dep, t, [d])
          : List<&2, M.Dep>}
      Equal.cong(List<&2, M.Dep>, List<&2, M.Dep>, y => h <> y, Rend.put(t, d), List.append(&2, M.Dep, t, [d]),
        put_new(t, d, rest(h, t, M.dep.name(d), new)))

def Laws.a_new_dependency_is_last(n, e, b, h, pa, pv, ds, ts, d, new):
  Equal.cong(List<&2, M.Dep>, M.Manifest, y => M.Manifest{n, e, b, h, pa, pv, y, ts},
    Rend.put(ds, d), List.append(&2, M.Dep, ds, [d]), put_new(ds, d, new))

# an entry taking what a section says keeps its name
def take_name(entry: M.Dep, now: M.Dep) -> {M.dep.name(Fold.take(entry, now)) == M.dep.name(entry) : String}:
  match entry:
    case M.Dep{name, h, f, src}:
      match now:
        case M.Dep{n, hash, file, got}:
          {==}

# whether or not a section says anything
def first_name(
  ds: List<&2, M.Dep>,
  +entry: M.Dep
) -> {M.dep.name(Fold.taken.first(ds, entry)) == M.dep.name(entry) : String}:
  match ds:
    case []:
      {==}
    case hd <> tl:
      take_name(entry, hd)

def Laws.shared_entries_keep_their_places(ds, run, bs):
  match ds:
    case []:
      {==}
    case +hd <> +tl:
      %Equal.sym(String, M.dep.name(Fold.entry.after(hd, run, bs)), M.dep.name(hd),
          first_name(List.append(&2, M.Dep, Fold.moved.all(bs, run, True{}, J.dep.at("", hd)),
            Fold.moved.all(bs, run, False{}, J.dep.at("", hd))), hd))
        : {_ <> Laws.names(Fold.entries.after(tl, run, bs)) == M.dep.name(hd) <> Laws.names(tl) : List<&2, String>}
      Equal.cong(List<&2, String>, List<&2, String>, y => M.dep.name(hd) <> y,
        Laws.names(Fold.entries.after(tl, run, bs)), Laws.names(tl),
        Laws.shared_entries_keep_their_places(tl, run, bs))

# the names of a list with one more
def names_append(
  ds: List<&2, M.Dep>,
  +x: M.Dep
) -> {Laws.names(List.append(&2, M.Dep, ds, [x])) == List.append(&2, String, Laws.names(ds), [M.dep.name(x)])
  : List<&2, String>}:
  match ds:
    case []:
      {==}
    case +hd <> +tl:
      Equal.cong(List<&2, String>, List<&2, String>, y => M.dep.name(hd) <> y,
        Laws.names(List.append(&2, M.Dep, tl, [x])), List.append(&2, String, Laws.names(tl), [M.dep.name(x)]),
        names_append(tl, x))

def Laws.a_new_shared_entry_is_last(key, ds, dir, next, named, new, asked):
  +empty : M.Dep = M.Dep{key, "", "", M.Hub{""}}
  +added : M.Dep = Fold.take(empty, Fold.key.entry(dir, key, ds))
  +all : List<&2, M.Dep> = List.append(&2, M.Dep, next, [added])
  %Equal.sym(Bool, String.is_empty(key), False{}, named)
    : {Laws.names(Bool.pick(List<&2, M.Dep>, Bool.and(Bool.not(_), Bool.and(Bool.not(Sh.has(next, key)),
      Sh.has(ds, key))), all, next)) == List.append(&2, String, Laws.names(next), [key]) : List<&2, String>}
  %Equal.sym(Bool, Sh.has(next, key), False{}, new)
    : {Laws.names(Bool.pick(List<&2, M.Dep>, Bool.and(Bool.not(_), Sh.has(ds, key)), all, next))
      == List.append(&2, String, Laws.names(next), [key]) : List<&2, String>}
  %Equal.sym(Bool, Sh.has(ds, key), True{}, asked)
    : {Laws.names(Bool.pick(List<&2, M.Dep>, _, all, next))
      == List.append(&2, String, Laws.names(next), [key]) : List<&2, String>}
  Equal.trans(List<&2, String>, Laws.names(all), List.append(&2, String, Laws.names(next), [M.dep.name(added)]),
    List.append(&2, String, Laws.names(next), [key]), names_append(next, added),
    Equal.cong(String, List<&2, String>, y => List.append(&2, String, Laws.names(next), [y]), M.dep.name(added), key,
      take_name(empty, Fold.key.entry(dir, key, ds))))

def Laws.a_shared_entry_is_not_added_twice(key, ds, dir, next, there):
  +all : List<&2, M.Dep> = List.append(&2, M.Dep, next,
    [Fold.take(M.Dep{key, "", "", M.Hub{""}}, Fold.key.entry(dir, key, ds))])
  %Equal.sym(Bool, Sh.has(next, key), True{}, there)
    : {Bool.pick(List<&2, M.Dep>, Bool.and(Bool.not(String.is_empty(key)), Bool.and(Bool.not(_), Sh.has(ds, key))),
      all, next) == next : List<&2, M.Dep>}
  %Equal.sym(Bool, Bool.and(Bool.not(String.is_empty(key)), False{}), False{},
      Str.and_false(Bool.not(String.is_empty(key))))
    : {Bool.pick(List<&2, M.Dep>, _, all, next) == next : List<&2, M.Dep>}
  {==}
