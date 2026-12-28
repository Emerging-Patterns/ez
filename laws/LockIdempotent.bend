# `ez lock` is idempotent: run on the world it just produced, it writes the
# same bytes.
#
# This guarantee is proved for a plain lock and for `ez lock --upgrade`.
# `after` (laws/defs/WorldAfterLock.bend) is the World a lock leaves for the
# next to read: a refused lock leaves the World it read; one that succeeded
# leaves every tree it laid read from BEND_LIB with the bytes laid. One that
# resolved an ask (laws/OpenAskResolved.bend) leaves the lock holding its pin,
# so the next has nothing to resolve. An upgrade also leaves the ledger it
# wrote, the committed sources as it rewrote them, and `.gitignore` as it left
# it. The remote does not change between the two runs: every question the
# second upgrade asks a remote is answered as the first run's answers say. Run
# again on that World, `ez lock --upgrade` writes the same bytes to
# ez.lock.toml (`upgrade_idempotent`), renders the same ledger model
# (`reupgrade_moves_nothing`), so writes no ez.toml (`upgrade_settles`), lays
# nothing new (`reupgrade_lays_nothing`), and writes no path but the lock
# (`reupgrade_writes_only_lock`), the last for a ledger whose vendored hashes
# hold no newline, as laws/GitignoreAllowlistIsLedger.bend's text layer
# requires. Each rests on the ez.toml the first run wrote reading back as the
# model it rendered, which is laws/WrittenLedgerReadsBack.bend, and each takes
# that as its premise `ReadsBack` of the asks it wrote (eztoml's round trip,
# trusted in src/toml/toml.bend). The second run finds the lock the first
# wrote beside that ez.toml, so an ask the first answered with an older lock's
# pin is answered with the pin just written, which is the same one
# (laws/LockPinsReadBack.bend). That rests on each name being given one
# section, as eztoml requires, which every law here takes as its premise
# `GivenOnce`.
#
# The key step is that a pin at its own tip is kept: the second run asks
# each selected pin the question the first asked, gets the tip it moved to,
# and checks the tree out again, which agrees with the hash, narHash and
# root the first run wrote. That a vendored tree laid under `.ez/lib` is
# read from BEND_LIB holds when BEND_LIB is `.ez/lib`, its default; with
# BEND_LIB elsewhere it is cloned again, and `clone_reproduces` says the
# lock is the same.
import Base
import ../src/ledger/manifest.bend as M
import ../src/ledger/ignore.bend as I
import ../src/check/str.bend as Str
import ../src/lock/plan.bend as P
import ../src/lock/lock.bend as L
import ../src/lock/world.bend as W
import ../src/lock/asks.bend as Asks
import ../src/add/world.bend as A
import ./defs/FetchedTrees.bend as D5
import ./defs/LedgerReadsBackPremise.bend as D1
import ./defs/LockInputs.bend as D2
import ./defs/SectionsGivenOnce.bend as D4
import ./defs/WorldAfterLock.bend as D3

# LAW: plain `ez lock` is idempotent. Run again on the World it leaves, it
# writes the same bytes to ez.lock.toml, or, when it refused, refuses again
# and writes none. A laid tree read from BEND_LIB is judged as the clone that
# passed was, which is `clone_reproduces` read backwards.
law lock_idempotent:
  for +w: W.World
  for e: {W.args.upgrade(w) == False{} : Bool}
  for on: D4.GivenOnce()
  {P.put(D3.after(w), "ez.lock.toml") == P.put(w, "ez.lock.toml") : P.Wrote}

# LAW: and it lays nothing new. On the World a lock that succeeded leaves, no
# tree that passes arrives by a clone or from the hub, so every tree the next
# lock reads that passes was read from BEND_LIB, and none is laid again.
law relock_lays_nothing:
  for +w: W.World
  for e: {W.args.upgrade(w) == False{} : Bool}
  for ok: {P.refuses(w) == False{} : Bool}
  for on: D4.GivenOnce()
  {D5.fresh.origins(D3.after(w)) == [] : List<&2, String>}

# `ez lock --upgrade` is idempotent too. Run again on the World it leaves,
# against a remote that did not change, every pin is at its own tip: the
# second run asks each selected pin's remote the question the first asked,
# gets the tip it moved to, finds the pin at it, and checks the tree out
# again, which agrees with the hash, narHash and root the first run wrote, so
# it keeps the pin. Nothing moves, so it writes no ez.toml, no source and no
# tree, and the lock it writes is the one the first run wrote.
#
# The second run reads ez.toml's bytes, and the ledger the first run wrote
# reads back as the model it rendered, `P.ledger.next`
# (`upgrade_reads_back`, laws/WrittenLedgerReadsBack.bend). An upgrade that
# moved nothing wrote no ledger, and reads back as it is. The upgrade laws
# of laws/UpgradeHoldsHub.bend, laws/UpgradeRevMovesForward.bend,
# laws/UpgradeOnlyNamedPackage.bend and laws/UpgradeTagFollows.bend are
# stated over the same model.

# the ledger whose text an upgrade that moved a pin writes to ez.toml: the
# asks of the ledger it moved to (laws/WrittenLedgerIsAsks.bend). Law
# vocabulary: ez never calls it.
def asks.next(+world: W.World) -> M.Manifest:
  Asks.ledger(Asks.written(W.ledger.of(world)), A.manifest.of(P.ledger.next(world)))

# LAW: `ez lock --upgrade`, run again on the World it leaves, writes the same
# bytes to ez.lock.toml, or, when it refused, refuses again and writes none
law upgrade_idempotent:
  for +w: W.World
  for u: {W.args.upgrade(w) == True{} : Bool}
  for rb: D1.ReadsBack(asks.next(w))
  for on: D4.GivenOnce()
  {P.put(D3.after(w), "ez.lock.toml") == P.put(w, "ez.lock.toml") : P.Wrote}

# LAW: and it moves nothing: the ledger model it renders is the one the first
# run rendered
law reupgrade_moves_nothing:
  for +w: W.World
  for u: {W.args.upgrade(w) == True{} : Bool}
  for rb: D1.ReadsBack(asks.next(w))
  for on: D4.GivenOnce()
  {P.ledger.next(D3.after(w)) == P.ledger.next(w) : M.Read}

# LAW: so, after one that succeeded, it does not write ez.toml
law upgrade_settles:
  for +w: W.World
  for u: {W.args.upgrade(w) == True{} : Bool}
  for +ok: {P.refuses(w) == False{} : Bool}
  for rb: D1.ReadsBack(asks.next(w))
  for on: D4.GivenOnce()
  {P.put(D3.after(w), "ez.toml") == P.Kept{} : P.Wrote}

# LAW: and it lays nothing new: every tree the first run laid is read from
# BEND_LIB, and no tree that passes arrives by a clone or from the hub
law reupgrade_lays_nothing:
  for +w: W.World
  for u: {W.args.upgrade(w) == True{} : Bool}
  for +ok: {P.refuses(w) == False{} : Bool}
  for rb: D1.ReadsBack(asks.next(w))
  for on: D4.GivenOnce()
  {D5.fresh.origins(D3.after(w)) == [] : List<&2, String>}

# LAW: and it writes no path but the lock: no ez.toml, no source and no
# `.gitignore`, since the `.gitignore` the first run left is already in sync
# with the ledger it left (`sync_idempotent`), for a ledger whose vendored
# hashes hold no newline, as a `0x` name never does
law reupgrade_writes_only_lock:
  for +w: W.World
  for +p: String
  for u: {W.args.upgrade(w) == True{} : Bool}
  for +ok: {P.refuses(w) == False{} : Bool}
  for ev: {Str.clear.all(I.vended(D2.ledger.deps(P.ledger.next(w))), '\n') == True{} : Bool}
  for ne: {String.eq("ez.lock.toml", p) == False{} : Bool}
  for rb: D1.ReadsBack(asks.next(w))
  for on: D4.GivenOnce()
  {P.put(D3.after(w), p) == P.Kept{} : P.Wrote}
