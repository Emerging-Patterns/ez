# A plain `ez lock` depends on a project's committed sources only through the
# packages they import. It leaves out every source that imports none, by hash
# or by name, before its first round, and from then on asks the same
# questions, ends on the same plan and records the same packages as a lock
# that read them all: whatever the project holds, whatever has been answered
# so far, and at a workspace root as in a project of its own. An `ez lock
# --upgrade` rewrites import lines, so it begins with every source. The lock
# after an `ez add` begins the same way (laws/AddRoundsPlanOnce.bend).
#
# This is internal behavior, not interface. Most of a project's sources
# import only each other, and every round of the lock reads the imports of
# every source it is given. If a source were left out that the lock needed, a
# package could be missing from ez.lock.toml.
import Base
import ../src/lock/world.bend as W
import ../src/lock/book.bend as Book
import ../src/lock/up.bend as Up
import ../src/lock/lock.bend as L
import ../src/lock/plan.bend as P
import ../src/ws/up.bend as U

# LAW: with the sources that import no package left out, a plain lock takes
# the step it takes on all of them
law sifted_steps_same:
  for +only: String
  for +here: String
  for +ledger: Maybe<&2, Book.Book>
  for listing: W.Listing
  for +replies: List<&2, W.Reply>
  for +ups: List<&2, Up.Reply>
  {P.step(P.world.sift(W.World{W.Args{False{}, only, here}, ledger, listing, replies, ups}))
    == P.step(W.World{W.Args{False{}, only, here}, ledger, listing, replies, ups}) : P.Step}

# LAW: whatever `ez lock` begins with, each round takes the step it takes on
# the whole World, upgrade or not, in a workspace or not
law begun_steps_same:
  for +back: U.Back
  for +world: W.World
  for +rs: List<&2, W.Reply>
  for +us: List<&2, Up.Reply>
  {U.step(U.begin.back(U.begin(back, world)), W.more(U.begin.world(U.begin(back, world)), rs, us))
    == U.step(back, W.more(world, rs, us)) : P.Step}

# LAW: and ends on the plan it ends on with the whole World
law begun_plan_same:
  for +back: U.Back
  for +world: W.World
  for +rs: List<&2, W.Reply>
  for +us: List<&2, Up.Reply>
  {U.plan(U.begin.back(U.begin(back, world)), W.more(U.begin.world(U.begin(back, world)), rs, us))
    == U.plan(back, W.more(world, rs, us)) : P.Plan}

# LAW: and records the packages it records with the whole World
law begun_packs_same:
  for +back: U.Back
  for +world: W.World
  for +rs: List<&2, W.Reply>
  for +us: List<&2, Up.Reply>
  {P.packs(W.more(U.begin.world(U.begin(back, world)), rs, us)) == P.packs(W.more(world, rs, us))
    : List<&2, L.Pack>}
