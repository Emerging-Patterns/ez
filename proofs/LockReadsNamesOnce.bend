# proofs of laws/LockReadsNamesOnce.bend
import Base
import ../laws/LockReadsNamesOnce.bend as Laws
import ./lemmas/NamesGiven.bend as N
import ../src/lock/world.bend as W
import ../src/lock/up.bend as Up
import ../src/lock/plan.bend as P
import ../src/lock/heard.bend as H

def Laws.step_given(args, ledger, listing, replies, ups):
  +nx = W.next(args, ledger, ups)
  N.planner_ups(P.fronts.moved(Up.next.swaps(nx), Some{P.fronts(listing)}), Up.next.asks(nx), W.here.of(args), nx,
    listing, replies, N.moved(Some{P.fronts(listing)}, Up.next.swaps(nx), listing, {==}))

def Laws.heard_step_given(hw):
  match hw:
    case H.World{+args, +ledger, +listing, +names, sure, +hs, +ups}:
      +nx = W.next(args, ledger, ups)
      N.heard_ups(P.fronts.moved(Up.next.swaps(nx), names), Up.next.asks(nx), W.here.of(args), nx, listing, hs,
        N.moved(names, Up.next.swaps(nx), listing, N.own(names, listing, sure)))

def Laws.heard_plan_given(held, nx, listing, hs, own):
  N.heard_plan(held, nx, listing, hs, own)
