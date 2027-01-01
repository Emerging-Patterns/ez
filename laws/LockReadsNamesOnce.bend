# What the committed sources name, the hashes and the names their headers
# import, is read once for a command's listing and held for every round that
# plans over it. A step from the names held is the step that reads them
# itself: the same questions, and the same plan. An upgrade that rewrites
# import lines reads the files it rewrites again.
#
# Internal, not interface: this ties what the interpreter runs to the `step`
# the command's other laws are stated over.
import Base
import ../src/lock/world.bend as W
import ../src/lock/book.bend as Book
import ../src/lock/plan.bend as P
import ../src/lock/up.bend as Up
import ../src/lock/heard.bend as H

# LAW: the planner's step given a listing's names is its step
law step_given:
  for +args: W.Args
  for +ledger: Maybe<&2, Book.Book>
  for +listing: W.Listing
  for +replies: List<&2, W.Reply>
  for +ups: List<&2, Up.Reply>
  {P.step.fronted(P.fronts(listing), W.World{args, ledger, listing, replies, ups})
    == P.step(W.World{args, ledger, listing, replies, ups}) : P.Step}

# LAW: and so is the step from the names a World of answers holds
law heard_step_given:
  for hw: H.World
  {H.step.fronted(hw) == H.step(hw) : P.Step}

# LAW: and the plan such a round ends on, given the names of the files it
# plans on, is its plan
law heard_plan_given:
  for held: Maybe<&2, P.Fronts>
  for +nx: Up.Next
  for +listing: W.Listing
  for +hs: List<&2, H.Heard>
  for +own: {P.fronts.or(held, W.listing.moved(Up.next.swaps(nx), listing))
    == P.fronts(W.listing.moved(Up.next.swaps(nx), listing)) : P.Fronts}
  {H.plan.with(held, nx, listing, hs) == H.plan(nx, listing, hs) : P.Plan}
