# proofs of laws/StepRunsThePlan.bend
import Base
import ../src/lock/plan.bend as P
import ../src/fetch/world.bend as F
import ../src/fetch/plan.bend as FP
import ../src/doctor/world.bend as DW
import ../src/doctor/plan.bend as DP
import ../src/ws/doctor.bend as WD
import ../src/pub/world.bend as PW
import ../src/pub/plan.bend as PP
import ../src/tool/world.bend as TW
import ../src/tool/plan.bend as TP
import ../src/lock/world.bend as LW
import ../src/lock/up.bend as Up
import ../src/lock/book.bend as Book
import ../src/ws/workspace.bend as WS
import ../src/ws/joint.bend as J
import ../src/ws/up.bend as U
import ../src/ledger/manifest.bend as M
import ../src/lock/lock.bend as L
import ../src/relock/relock.bend as R
import ../src/add/plan.bend as AP
import ../src/add/relock.bend as AR
import ../src/ws/relock.bend as Rel
import ../laws/StepRunsThePlan.bend as Laws

# `ez fetch`. The step and the plan take the ledger and the lock apart the
# same way, so each lemma follows one of them a level down.

# LAW: the questions decide whether the parts' plan runs, and nothing else
law fetch_asks_ran:
  for asks: List<&2, F.Ask>
  for ps: List<&2, FP.Pt>
  for +ms: List<&2, FP.Nm>
  {Laws.ran.fetch(FP.step.asks(asks, ps, ms), FP.parts.plan(ps, ms)) == FP.parts.plan(ps, ms)
    : P.Plan}

def fetch_asks_ran(asks, _ps, _ms):
  match asks:
    case []:
      {==}
    case _h <> _t:
      {==}

# LAW: and the step asks the questions it was given
law fetch_asks_asked:
  for asks: List<&2, F.Ask>
  for ps: List<&2, FP.Pt>
  for +ms: List<&2, FP.Nm>
  {Laws.asked.fetch(FP.step.asks(asks, ps, ms)) == asks : List<&2, F.Ask>}

def fetch_asks_asked(asks, _ps, _ms):
  match asks:
    case []:
      {==}
    case _h <> _t:
      {==}

# LAW: with the ledger there, the lock decides
law fetch_lock_ran:
  for got: Maybe<&2, String>
  for +world: F.World
  {Laws.ran.fetch(FP.step.lock(got, world), FP.plan.lock(got, world)) == FP.plan.lock(got, world)
    : P.Plan}

def fetch_lock_ran(got, world):
  match got:
    case None{}:
      {==}
    case Some{_text}:
      fetch_asks_ran(
        List.append(&2, F.Ask,
          FP.asks.of(FP.parts.of(F.sects(world), world), F.here(world), L.lock.hub(F.sects(world))),
          FP.names.asks(FP.name.parts.of(F.sects(world), world))),
        FP.parts.of(F.sects(world), world), FP.name.parts.of(F.sects(world), world))

# LAW: and the asks a lock leaves are what the step asks
law fetch_lock_asked:
  for got: Maybe<&2, String>
  for +world: F.World
  {Laws.asked.fetch(FP.step.lock(got, world)) == FP.wants.lock(got, world) : List<&2, F.Ask>}

def fetch_lock_asked(got, world):
  match got:
    case None{}:
      {==}
    case Some{_text}:
      fetch_asks_asked(
        List.append(&2, F.Ask,
          FP.asks.of(FP.parts.of(F.sects(world), world), F.here(world), L.lock.hub(F.sects(world))),
          FP.names.asks(FP.name.parts.of(F.sects(world), world))),
        FP.parts.of(F.sects(world), world), FP.name.parts.of(F.sects(world), world))

# LAW: and before that the ledger
law fetch_led_ran:
  for led: Bool
  for got: Maybe<&2, String>
  for +world: F.World
  {Laws.ran.fetch(FP.step.led(led, got, world), FP.plan.led(led, got, world))
    == FP.plan.led(led, got, world) : P.Plan}

def fetch_led_ran(led, got, world):
  match led:
    case False{}:
      {==}
    case True{}:
      fetch_lock_ran(got, world)

# LAW: likewise for the questions
law fetch_led_asked:
  for led: Bool
  for got: Maybe<&2, String>
  for +world: F.World
  {Laws.asked.fetch(FP.step.led(led, got, world)) == FP.wants.led(led, got, world)
    : List<&2, F.Ask>}

def fetch_led_asked(led, got, world):
  match led:
    case False{}:
      {==}
    case True{}:
      fetch_lock_asked(got, world)

def Laws.fetch_step_runs_plan(world):
  fetch_led_ran(F.ledger(world), F.lock(world), world)

def Laws.fetch_step_asks_wants(world):
  fetch_led_asked(F.ledger(world), F.lock(world), world)

# `ez doctor`: the step and the plan read the same fields of the World

# LAW: the doctor's questions decide whether its plan runs, and nothing else
law doctor_asks_ran:
  for asks: List<&2, DW.Ask>
  for +ledger: M.Read
  for +cc: String
  for +lib: String
  for lock: Maybe<&2, String>
  for +rs: List<&2, DW.Reply>
  for cs: List<&2, DP.Note>
  {Laws.ran.doctor(DP.step.asks(asks, ledger, cc, lib, lock, rs, cs),
    DP.plan.of(ledger, cc, lib, lock, rs, cs)) == DP.plan.of(ledger, cc, lib, lock, rs, cs) : P.Plan}

def doctor_asks_ran(asks, _ledger, _cc, _lib, _lock, _rs, _cs):
  match asks:
    case []:
      {==}
    case _h <> _t:
      {==}

# LAW: and the step asks the questions it was given
law doctor_asks_asked:
  for asks: List<&2, DW.Ask>
  for +ledger: M.Read
  for +cc: String
  for +lib: String
  for lock: Maybe<&2, String>
  for +rs: List<&2, DW.Reply>
  for cs: List<&2, DP.Note>
  {Laws.asked.doctor(DP.step.asks(asks, ledger, cc, lib, lock, rs, cs)) == asks : List<&2, DW.Ask>}

def doctor_asks_asked(asks, _ledger, _cc, _lib, _lock, _rs, _cs):
  match asks:
    case []:
      {==}
    case _h <> _t:
      {==}

def Laws.doctor_step_runs_plan(world):
  doctor_asks_ran(
    DP.open(List.append(&2, DW.Ask,
      DP.asks.of(DP.ledger.seen(DW.read(world)), DW.cc(world), DW.lib(world), DW.lock(world)),
      DP.trees.of(DW.ledger(world), DW.lock(world), DW.lock(world), DW.replies(world))),
      DW.replies(world)),
    DP.ledger.seen(DW.read(world)), DW.cc(world), DW.lib(world), DW.lock(world), DW.replies(world),
    DP.checked(world))

def Laws.doctor_step_asks_wants(world):
  doctor_asks_asked(
    DP.open(List.append(&2, DW.Ask,
      DP.asks.of(DP.ledger.seen(DW.read(world)), DW.cc(world), DW.lib(world), DW.lock(world)),
      DP.trees.of(DW.ledger(world), DW.lock(world), DW.lock(world), DW.replies(world))),
      DW.replies(world)),
    DP.ledger.seen(DW.read(world)), DW.cc(world), DW.lib(world), DW.lock(world), DW.replies(world),
    DP.checked(world))

# the workspace doctor passes the doctor's step on

# LAW: whatever the doctor's step, the workspace's runs the workspace's plan
law workspace_of_ran:
  for st: DP.Step
  for back: WD.Back
  for +world: DW.World
  {Laws.ran.doctor(WD.step.of(st, back, world), WD.plan(back, world)) == WD.plan(back, world)
    : P.Plan}

def workspace_of_ran(st, _back, _world):
  match st:
    case DP.Asking{_asks}:
      {==}
    case DP.Run{_pl}:
      {==}

# LAW: and asks what the doctor's asks
law workspace_of_asked:
  for st: DP.Step
  for back: WD.Back
  for +world: DW.World
  {Laws.asked.doctor(WD.step.of(st, back, world)) == Laws.asked.doctor(st) : List<&2, DW.Ask>}

def workspace_of_asked(st, _back, _world):
  match st:
    case DP.Asking{_asks}:
      {==}
    case DP.Run{_pl}:
      {==}

def Laws.workspace_doctor_step_runs_plan(back, world):
  workspace_of_ran(DP.step(world), back, world)

def Laws.workspace_doctor_step_asks(back, world):
  workspace_of_asked(DP.step(world), back, world)

# `ez publish` and `ez tool`: the step and the plan read one verdict

# LAW: whatever the publish's verdict, a step that runs runs its plan
law publish_v_ran:
  for v: PP.Verdict
  for +world: PW.World
  {Laws.ran.publish(PP.step.v(v, world), PP.plan.v(v, world)) == PP.plan.v(v, world) : P.Plan}

def publish_v_ran(v, _world):
  match v:
    case PP.Go{}:
      {==}
    case PP.Pending{_asks}:
      {==}
    case PP.Stop{_why}:
      {==}

def Laws.publish_step_runs_plan(world):
  publish_v_ran(PP.decide(world), world)

# LAW: whatever the tool command's verdict, a step that runs runs its plan
law tool_v_ran:
  for v: TP.Verdict
  for +world: TW.World
  {Laws.ran.tool(TP.step.v(v, world), TP.plan.v(v, world)) == TP.plan.v(v, world) : TP.Plan}

def tool_v_ran(v, _world):
  match v:
    case TP.Go{}:
      {==}
    case TP.Pending{_as, _us}:
      {==}
    case TP.Stop{_why}:
      {==}

def Laws.tool_step_runs_plan(world):
  tool_v_ran(TP.decide(world), world)

# `ez lock`: the step and the plan are read from one decision

# LAW: with nothing left to ask, the step of a project of its own runs the
# plan of that decision
law lock_pkgs_ran:
  for asks: List<&2, LW.Ask>
  for names: List<&2, LW.Ask>
  for +nx: Up.Next
  for +listing: LW.Listing
  for +replies: List<&2, LW.Reply>
  for +world: LW.World
  {Laws.ran.lock(P.step.pkgs(asks, names, nx, listing, replies), U.Alone{}, world,
    P.plan.of(nx, listing, replies)) == P.plan.of(nx, listing, replies) : P.Plan}

def lock_pkgs_ran(asks, names, _nx, _listing, _replies, _world):
  match asks:
    case _h <> _t:
      {==}
    case []:
      match names:
        case []:
          {==}
        case _h <> _t:
          {==}

# LAW: whatever the upgrade still asks
law lock_ups_ran:
  for ups: List<&2, Up.Ask>
  for +here: String
  for +nx: Up.Next
  for +listing: LW.Listing
  for +replies: List<&2, LW.Reply>
  for +world: LW.World
  {Laws.ran.lock(P.step.ups(ups, here, nx, listing, replies), U.Alone{}, world,
    P.plan.of(nx, listing, replies)) == P.plan.of(nx, listing, replies) : P.Plan}

def lock_ups_ran(ups, here, nx, listing, replies, world):
  match ups:
    case []:
      lock_pkgs_ran(P.wants.of(here, nx, listing, replies), P.names.wants.of(nx, listing, replies), nx,
        listing, replies, world)
    case _h <> _t:
      {==}

# LAW: whatever a workspace root's step, the plan it runs is the workspace's
law lock_back_ran:
  for st: P.Step
  for +book: Book.Book
  for +spec: WS.Spec
  for +fs: List<&2, J.Found>
  for +lock: String
  for +world: LW.World
  {Laws.ran.lock(st, U.Back{book, spec, fs, lock}, world, U.plan(U.Back{book, spec, fs, lock}, world))
    == U.plan(U.Back{book, spec, fs, lock}, world) : P.Plan}

def lock_back_ran(st, _book, _spec, _fs, _lock, _world):
  match st:
    case P.Asking{_asks, _ups, _names}:
      {==}
    case P.Run{_pl}:
      {==}

def Laws.lock_step_runs_plan(back, world):
  match back:
    case U.Back{+book, +spec, +fs, +lock}:
      lock_back_ran(U.step(U.Back{book, spec, fs, lock}, world), book, spec, fs, lock, world)
    case U.Alone{}:
      match world:
        case LW.World{+args, +ledger, +listing, +replies, +ups}:
          +nx = LW.next(args, ledger, ups)
          lock_ups_ran(Up.next.asks(nx), LW.here.of(args), nx, listing, replies,
            LW.World{args, ledger, listing, replies, ups})

# ---------------------------------------------------------------------------
# the add

# LAW: a round of the lock's questions runs the plan when there are none
law add_asks_ran:
  for asks: List<&2, LW.Ask>
  for +pl: P.Plan
  {Laws.ran.add(AR.next.asks(asks, _u => pl), pl) == pl : P.Plan}

def add_asks_ran(asks, _pl):
  match asks:
    case []:
      {==}
    case _hd <> _tl:
      {==}

# LAW: so an add in a project of its own, once it is planned
law add_made_ran:
  for refused: Bool
  for +world: AR.World
  {Laws.ran.add(AR.next.made(refused, world), AR.plan(world)) == AR.plan(world) : P.Plan}

def add_made_ran(refused, world):
  match refused:
    case True{}:
      {==}
    case False{}:
      add_asks_ran(R.asks(P.step(AR.lock.world(world))), AR.plan(world))

# LAW: and in a workspace
law add_ws_made_ran:
  for refused: Bool
  for +root: Rel.Rooted
  for +world: AR.World
  {Laws.ran.add(Rel.add.next.made(refused, root, world), Rel.add.plan(root, world)) == Rel.add.plan(root, world)
    : P.Plan}

def add_ws_made_ran(refused, root, world):
  match refused:
    case True{}:
      {==}
    case False{}:
      add_asks_ran(R.asks(Rel.lock.step(Rel.add.lock(root, world))), Rel.add.plan(root, world))

# LAW: whatever the add's own step is
law add_own_ran:
  for nx: AP.Next
  for +world: AR.World
  {Laws.ran.add(AR.next.add(nx, world), AR.plan(world)) == AR.plan(world) : P.Plan}

def add_own_ran(nx, world):
  match nx:
    case AP.AskGit{_asks}:
      {==}
    case AP.AskHub{_asks}:
      {==}
    case AP.Planned{pl}:
      add_made_ran(R.refuses(pl), world)

# LAW: and in a workspace
law add_ws_ran:
  for nx: AP.Next
  for +root: Rel.Rooted
  for +world: AR.World
  {Laws.ran.add(Rel.add.next.add(nx, root, world), Rel.add.plan(root, world)) == Rel.add.plan(root, world)
    : P.Plan}

def add_ws_ran(nx, root, world):
  match nx:
    case AP.AskGit{_asks}:
      {==}
    case AP.AskHub{_asks}:
      {==}
    case AP.Planned{pl}:
      add_ws_made_ran(R.refuses(pl), root, world)

def Laws.add_step_runs_plan(ws, world):
  match ws:
    case Rel.Own{}:
      add_own_ran(AP.next(AR.add(world)), world)
    case Rel.Inside{+root}:
      add_ws_ran(AP.next(AR.add(world)), root, world)
