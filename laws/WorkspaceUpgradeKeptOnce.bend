# `ez lock --upgrade` at a workspace root makes the World it plans on once.
# The files the upgrade rewrites, the joint ledger over them and its members'
# packages hash every member, and come of the ledgers, the lock being
# rewritten, the committed files and `--package`, which no round of questions
# changes. So the interpreter makes them before the first round (`U.kept`,
# which `kept_reads_args_and_files` says reads the World's arguments and files
# alone), and every round, the plan and the note about doubled packages are
# put to what was kept. Each is what it was when every round made them again:
# the step (`kept_step`), the World the lock plans on (`kept_plans_on`), the
# plan that runs (`kept_runs_plan`) and that plan with its note
# (`kept_note`). With no member moving, the rounds that find which members
# move are not run, and what is kept is what they would have made
# (`kept_is_cascade`). The plan that runs is made from the plan the last step
# already made, so what an upgrade decides is decided once.
#
# This guarantee is proved over the pure steps. That the interpreter keeps
# what `U.kept` gave it from the first round to the last is trusted in
# src/ez/app.bend.
#
# Internal, not interface: this ties the interpreter's steps to the `step` and
# `plan` the command's other laws are stated over.
import Base
import ../src/lock/world.bend as W
import ../src/lock/up.bend as Up
import ../src/lock/plan.bend as P
import ../src/lock/heard.bend as H
import ../src/lock/book.bend as Book
import ../src/ws/up.bend as U
import ../src/ws/joint.bend as J
import ../src/ws/moved.bend as Mv
import ../src/versions/said.bend as Said
import ../src/lock/along.bend as Al

# the moves of the cascade over a World's files. Law vocabulary.
def cascaded(book: Book.Book, +fs: List<&2, J.Found>, lock: String, +world: W.World) -> List<&2, Mv.Shift>:
  Mv.cascade(Mv.ctx(book, fs, U.files.of(world), lock, W.args.only(world)))

# the plan the interpreter runs from what it kept when its step runs one, or
# `other` when it asks instead. Law vocabulary: ez never calls it.
def ran.kept(st: P.Step, +back: U.Back, +world: W.World, other: P.Plan) -> P.Plan:
  match st:
    case P.Asking{_asks, _ups, _names}:
      other
    case P.Run{pl}:
      U.ran.kept(U.kept(back, world), back, pl, world)

# the command's plan with its note, from what was kept. Law vocabulary.
def noted.kept(
  st: P.Step,
  from: Al.From,
  held: Maybe<&2, H.Held>,
  +back: U.Back,
  +world: W.World,
  other: P.Plan
) -> P.Plan:
  match st:
    case P.Asking{_asks, _ups, _names}:
      other
    case P.Run{pl}:
      Said.ended.kept(U.kept(back, world), from, held, back, world, pl)

# and made again, as the other laws state it. Law vocabulary.
def noted(
  st: P.Step,
  from: Al.From,
  held: Maybe<&2, H.Held>,
  back: U.Back,
  world: W.World,
  other: P.Plan
) -> P.Plan:
  match st:
    case P.Asking{_asks, _ups, _names}:
      other
    case P.Run{pl}:
      Said.ended(from, held, back, world, pl)

# LAW: what is kept is read from the World's arguments and files, so no answer
# and no ledger a lock begins from changes it
law kept_reads_args_and_files:
  for back: U.Back
  for +args: W.Args
  for led: Maybe<&2, Book.Book>
  for led2: Maybe<&2, Book.Book>
  for +listing: W.Listing
  for rs: List<&2, W.Reply>
  for rs2: List<&2, W.Reply>
  for us: List<&2, Up.Reply>
  for us2: List<&2, Up.Reply>
  {U.kept(back, W.World{args, led, listing, rs, us}) == U.kept(back, W.World{args, led2, listing, rs2, us2}) : U.Kept}

# LAW: what an upgrade keeps is what the rounds of the cascade make, though
# with no member to move it runs none of them
law kept_is_cascade:
  for +book: Book.Book
  for +fs: List<&2, J.Found>
  for +lock: String
  for +world: W.World
  {U.keep(book, fs, lock, world) == U.keep.moves(cascaded(book, fs, lock, world), book, fs, world) : U.Kept}

# LAW: a round's step from what was kept is the command's step
law kept_step:
  for back: U.Back
  for +hw: H.World
  {U.step.kept(U.kept(back, H.world(hw)), back, hw) == U.step(back, H.world(hw)) : P.Step}

# LAW: the World the lock plans on is the same
law kept_plans_on:
  for +back: U.Back
  for +world: W.World
  {U.plans.kept(U.kept(back, world), back, world) == U.plans.on(back, world) : W.World}

# LAW: a step that runs a plan runs, from what was kept, the command's plan of
# that World
law kept_runs_plan:
  for +back: U.Back
  for +world: W.World
  {ran.kept(U.step(back, world), back, world, U.plan(back, world)) == U.plan(back, world) : P.Plan}

# LAW: and says after it what it said
law kept_note:
  for from: Al.From
  for held: Maybe<&2, H.Held>
  for +back: U.Back
  for +world: W.World
  for +other: P.Plan
  {noted.kept(U.step(back, world), from, held, back, world, other)
    == noted(U.step(back, world), from, held, back, world, other) : P.Plan}
