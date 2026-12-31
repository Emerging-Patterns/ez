# A dependency that `ez add` records again, at another version say, stays
# where it stood, and a new one goes after the rest. ez.toml lists the
# dependencies in the model's order and ez.lock.toml takes that order, so an
# add changes the lines of the one dependency and moves none. The same holds
# for a ledger's own `[deps.*]`, a member's or a root's, and for the root's
# `[workspace.deps.*]`.
#
# The planners record a dependency with `Rend.add.keep`, which is `Rend.add`
# on it; what a shared entry says after a plan is `Fold.entries.after`, and
# one newly shared goes in by `Fold.add.entry`.
import Base
import ../src/ledger/manifest.bend as M
import ../src/ledger/render.bend as Rend
import ../src/ws/shared.bend as Sh
import ../src/ws/folded.bend as Fold

# whether no dependency of the list has this name. Law vocabulary: ez never
# calls these.
def absent(ds: List<&2, M.Dep>, +name: String) -> Bool:
  match ds:
    case []:
      True{}
    case hd <> tl:
      rest = absent(tl, name)
      Bool.and(Bool.not(String.eq(M.dep.name(hd), name)), rest)

# the names of a list, in its order
def names(ds: List<&2, M.Dep>) -> List<&2, String>:
  match ds:
    case []:
      []
    case hd <> tl:
      M.dep.name(hd) <> names(tl)

# LAW: a dependency that is there is replaced where it stands, and every other
# one stands where it did, whatever the ledger holds around it
law a_dependency_there_keeps_its_place:
  for +n: String
  for +e: String
  for +b: String
  for +h: String
  for +pa: String
  for +pv: String
  for +before: List<&2, M.Dep>
  for +there: M.Dep
  for +behind: List<&2, M.Dep>
  for +ts: List<&2, M.Cli>
  for +d: M.Dep
  for +same: {String.eq(M.dep.name(there), M.dep.name(d)) == True{} : Bool}
  for +ahead: {absent(before, M.dep.name(d)) == True{} : Bool}
  for +after: {absent(behind, M.dep.name(d)) == True{} : Bool}
  {Rend.add(M.Manifest{n, e, b, h, pa, pv, List.append(&2, M.Dep, before, there <> behind), ts}, d)
    == M.Manifest{n, e, b, h, pa, pv, List.append(&2, M.Dep, before, d <> behind), ts} : M.Manifest}

# LAW: a new one goes after all there were, which stand as they did
law a_new_dependency_is_last:
  for +n: String
  for +e: String
  for +b: String
  for +h: String
  for +pa: String
  for +pv: String
  for +ds: List<&2, M.Dep>
  for +ts: List<&2, M.Cli>
  for +d: M.Dep
  for +new: {absent(ds, M.dep.name(d)) == True{} : Bool}
  {Rend.add(M.Manifest{n, e, b, h, pa, pv, ds, ts}, d)
    == M.Manifest{n, e, b, h, pa, pv, List.append(&2, M.Dep, ds, [d]), ts} : M.Manifest}

# LAW: whatever a plan does to the sections that take them, the shared entries
# keep their names and their order
law shared_entries_keep_their_places:
  for +ds: List<&2, M.Dep>
  for +run: Fold.Run
  for +bs: List<&2, Fold.Both>
  {names(Fold.entries.after(ds, run, bs)) == names(ds) : List<&2, String>}

# LAW: an entry newly shared goes after the ones there were
law a_new_shared_entry_is_last:
  for +key: String
  for +ds: List<&2, M.Dep>
  for +dir: String
  for +next: List<&2, M.Dep>
  for +named: {String.is_empty(key) == False{} : Bool}
  for +new: {Sh.has(next, key) == False{} : Bool}
  for +asked: {Sh.has(ds, key) == True{} : Bool}
  {names(Fold.add.entry(key, ds, dir, next)) == List.append(&2, String, names(next), [key]) : List<&2, String>}

# LAW: and one already shared is not added again
law a_shared_entry_is_not_added_twice:
  for +key: String
  for +ds: List<&2, M.Dep>
  for +dir: String
  for +next: List<&2, M.Dep>
  for +there: {Sh.has(next, key) == True{} : Bool}
  {Fold.add.entry(key, ds, dir, next) == next : List<&2, M.Dep>}
