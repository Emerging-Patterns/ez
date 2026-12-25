import Base
import ../src/ledger/manifest.bend as M
import ../src/lock/plan.bend as P
import ../src/lock/world.bend as W
import ./defs/LockInputs.bend as D1

# LAW: and the ledger a plain lock leaves is ez.toml as it reads, when each of
# its asks is answered. One that is not is resolved
# (laws/OpenAskResolved.bend), and ez.toml still stays as it is
# (laws/PlainLockKeepsLedger.bend).
law plain_lock_ledger_next:
  for w: W.World
  for e: {W.args.upgrade(w) == False{} : Bool}
  for shut: {D1.shut(W.ledger.of(w)) == True{} : Bool}
  {P.ledger.next(w) == W.parsed(W.ledger.of(w)) : M.Read}
