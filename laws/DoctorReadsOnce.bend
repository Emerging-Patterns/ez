# `ez doctor` reads three things out of its World in every round and again in
# its plan: what the lock's text is, the names the lock records, and which
# texts of each package import a package. Each is worked out when it arrives
# and kept beside it (`Kept.Lock`, `Kept.Tree`), with a proof that it is the
# reading of what it is kept beside.
#
# So the doctor asks the same questions and says the same lines, over a
# project of its own or at a workspace root, as when it reads all three again
# (`kept_readings_step`), round after round (`kept_readings_start`,
# `kept_readings_grow`).
#
# This guarantee is proved over the pure steps. That the interpreter goes
# round on the World it was handed is trusted in src/ez/app.bend.
import Base
import ../src/doctor/world.bend as DW
import ../src/doctor/plan.bend as DP
import ../src/doctor/kept.bend as Kept
import ../src/ws/doctor.bend as WD

# LAW: with its readings kept, the doctor takes the step it takes over the
# World alone
law kept_readings_step:
  for +back: WD.Back
  for +kw: Kept.World
  {Kept.step(back, kw) == WD.step(back, Kept.world(kw)) : DP.Step}

# LAW: the first round starts from the World itself
law kept_readings_start:
  for world: DW.World
  {Kept.world(Kept.start(world)) == world : DW.World}

# LAW: and each round adds the answers it heard, and nothing else
law kept_readings_grow:
  for kw: Kept.World
  for +rs: List<&2, DW.Reply>
  {Kept.world(Kept.more(kw, rs)) == DW.more(Kept.world(kw), rs) : DW.World}
