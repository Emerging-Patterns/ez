# proofs of laws/LockHoldsEveryImport.bend
import Base
import ../src/pkg/pkg.bend as K
import ../src/lock/lock.bend as L
import ../src/lock/world.bend as W
import ../src/lock/plan.bend as P
import ../laws/LockHoldsEveryImport.bend as Laws
import ./lemmas/WalkReach.bend as R
import ./lemmas/ImportsRead.bend as Read
import ./lemmas/MadeLockNames.bend as Names
import ./lemmas/MadeLockFacts.bend as Made

# A lock is made only of a walk that settled, with nothing refused and
# nothing left to ask. Such a walk holds every hash it was started from, and
# every import of every package it holds.
def Laws.lock_holds_roots(text, led, stop, fs, js, made, hash, root):
  +ns = P.table(led, js)
  +qu = P.queue(led, fs, ns)
  R.walk_holds(P.walk.fuel(qu, js), L.ledger.read(led), ns, js, P.Walk{qu, [], [], ""}, hash,
    Made.lock_settled(text, led, stop, W.Listed{fs}, js, made),
    R.known_queued(qu, [], [], hash, root))

def Laws.lock_holds_imports(text, led, stop, fs, js, made, pack, in_lock, hash, imports):
  +ns = P.table(led, js)
  +qu = P.queue(led, fs, ns)
  R.walk_closed(P.walk.fuel(qu, js), L.ledger.read(led), ns, js, qu, pack, hash,
    Made.lock_settled(text, led, stop, W.Listed{fs}, js, made), in_lock, imports)

def Laws.lock_resolves_names(text, led, stop, fs, js, made, pack, in_lock, nv, imports):
  Names.imported_resolved(text, led, stop, W.Listed{fs}, js, made, pack, in_lock, nv, imports)

def Laws.package_hash_import_followed(ns, before, src, after, spec, there, hub):
  +ms = L.imports(List.append(&2, String, before, src <> after))
  R.holds_left(L.specs(ms), L.name.hashes(ns, L.named(ms)), L.spec.hash(spec),
    Read.specs_hold(ms, spec, Read.imports_hold(before, src, after, spec, there), hub))

def Laws.package_name_import_followed(ns, before, src, after, spec, there, named, known):
  +ms = L.imports(List.append(&2, String, before, src <> after))
  +nv = K.named.of(spec)
  R.holds_right(L.specs(ms), L.name.hashes(ns, L.named(ms)), L.name.find(ns, nv),
    Read.hashes_hold(L.named(ms), ns, nv,
      Read.named_hold(ms, spec, Read.imports_hold(before, src, after, spec, there), named), known))
