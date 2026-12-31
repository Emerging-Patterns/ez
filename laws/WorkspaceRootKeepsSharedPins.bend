# A command that edits the root's ez.toml plans the lock over the ledger it
# leaves there. That ledger's own sections need not take every entry the
# workspace shares: `ez remove` may take the root's section of one the members
# take, or a section of something else while only they take one. So the ledger
# is read with the pin the root's lock had for each shared entry, ahead of
# those of its own sections. Without it the entry is an ask with no answer, and
# the command refuses with "ez.toml asks for something ez.lock.toml does not
# hold" though the lock holds it.
#
# A record under a name that is not shared is not carried: what the command
# removed stays removed. A command in a member leaves the root's ledger as it
# was, and `ez add` in a workspace that shares is planned over a root with no
# shared table (ws/folded.bend), so neither is changed.
#
# this is also internal behavior: the laws are over src/ws/shared.bend, and
# src/ws/relock.bend plans with it (laws/WorkspaceAddRemoveRelock.bend).
import Base
import ../src/ledger/manifest.bend as M
import ../src/lock/lock.bend as L
import ../src/lock/book.bend as Book
import ../src/ws/shared.bend as Sh

# LAW: a shared entry the lock had a record for is read with that record,
# whatever the sections of the ledger left
law shared_pin_kept:
  for +recs: List<&2, M.Dep>
  for +ds: List<&2, M.Dep>
  for +shared: List<&2, M.Dep>
  for +name: String
  for +sharing: {Sh.has(shared, name) == True{} : Bool}
  for +held: {Sh.has(recs, name) == True{} : Bool}
  {M.find(List.append(&2, M.Dep, Sh.pins(recs, shared), ds), name) == M.find(recs, name) : M.Dep}

# LAW: and a record under a name that is not shared is not carried
law unshared_pin_dropped:
  for +hd: M.Dep
  for +tl: List<&2, M.Dep>
  for +shared: List<&2, M.Dep>
  for +not: {Sh.has(shared, M.dep.name(hd)) == False{} : Bool}
  {Sh.pins(hd <> tl, shared) == Sh.pins(tl, shared) : List<&2, M.Dep>}

# LAW: the ledger left at the root has its own text, directory and tool pins,
# and for dependencies the shared records ahead of its own
law root_ledger_pinned:
  for +text: String
  for +dir: String
  for +ds: List<&2, M.Dep>
  for +ts: List<&2, M.Cli>
  for +was: String
  for +wdir: String
  for +recs: List<&2, M.Dep>
  for +wts: List<&2, M.Cli>
  for +shared: List<&2, M.Dep>
  {Sh.left.pinned(Book.Book{text, dir, L.Pins{ds, ts}}, Book.Book{was, wdir, L.Pins{recs, wts}}, shared)
    == Book.Book{text, dir, L.Pins{List.append(&2, M.Dep, Sh.pins(recs, shared), ds), ts}} : Book.Book}
