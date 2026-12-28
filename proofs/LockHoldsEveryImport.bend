# proofs of laws/LockHoldsEveryImport.bend
import Base
import ../src/lock/lock.bend as L
import ../src/lock/world.bend as W
import ../src/lock/plan.bend as P
import ../laws/LockHoldsEveryImport.bend as Laws
import ./lemmas/WalkReach.bend as R
import ./lemmas/MadeLockFacts.bend as Made

# A lock is made only of a walk that settled, with nothing refused and
# nothing left to ask. Such a walk holds every hash it was started from, and
# every import of every package it holds.
def Laws.lock_holds_roots(text, led, stop, fs, js, made, hash, root):
  +ns = P.table(led, js)
  +qu = P.queue(led, fs, ns)
  R.walk_holds(P.walk.fuel(qu, ns, js), L.ledger.read(led), ns, js, P.Walk{qu, [], [], ""}, hash,
    Made.lock_settled(text, led, stop, W.Listed{fs}, js, made),
    R.known_queued(qu, [], [], hash, root))

def Laws.lock_holds_imports(text, led, stop, fs, js, made, pack, in_lock, hash, imports):
  +ns = P.table(led, js)
  +qu = P.queue(led, fs, ns)
  R.walk_closed(P.walk.fuel(qu, ns, js), L.ledger.read(led), ns, js, qu, pack, hash,
    Made.lock_settled(text, led, stop, W.Listed{fs}, js, made), in_lock, imports)
