# proofs of laws/AddRoundsPlanOnce.bend
import Base
import ../src/check/eq.bend as Eq
import ../src/check/str.bend as Str
import ../src/lock/plan.bend as P
import ../src/lock/world.bend as W
import ../src/lock/up.bend as Up
import ../src/lock/lock.bend as L
import ../src/relock/relock.bend as R
import ../src/add/world.bend as A
import ../src/add/plan.bend as AP
import ../src/add/hub.bend as H
import ../src/add/relock.bend as AR
import ../src/add/moves.bend as Mvs
import ../src/ledger/render.bend as Rend
import ../src/ws/up.bend as U
import ../src/ws/workspace.bend as WS
import ../src/ws/joint.bend as J
import ../src/lock/book.bend as Book
import ../src/ws/relock.bend as Rel
import ../src/ws/rounds.bend as Rd
import ../src/ws/moved.bend as Mv
import ../src/remove/relock.bend as RR
import ../laws/StepRunsThePlan.bend as Ran
import ./StepRunsThePlan.bend as PStepRunsThePlan
import ../laws/PlainLockReadsImporters.bend as L1
import ../laws/AddRoundsPlanOnce.bend as Laws
import ../laws/WorkspaceAddJoinedOnce.bend as J1
import ./WorkspaceAddJoinedOnce.bend as PJoinedOnce
import ./PlainLockReadsImporters.bend as PPlainLockReadsImporters

# ---------------------------------------------------------------------------
# the plan a round takes from its step

# the plain lock's, on the project's own World
law step_own:
  for st: P.Step
  for +world: W.World
  for run: {Ran.ran.lock(st, U.Alone{}, world, U.plan(U.Alone{}, world)) == U.plan(U.Alone{}, world) : P.Plan}
  for +lk: Rel.Lock
  for el: {Rel.lock.plan(lk) == P.plan(world) : P.Plan}
  {Rd.ran.still(st, lk) == Rel.lock.plan(lk) : P.Plan}

def step_own(st, world, run, lk, el):
  match st:
    case P.Asking{_asks, _ups, _names}:
      {==}
    case P.Run{_pl}:
      Equal.trans(P.Plan, _pl, P.plan(world), Rel.lock.plan(lk), run,
        Equal.sym(P.Plan, Rel.lock.plan(lk), P.plan(world), el))

# at a workspace root, whether or not a line is stale
law step_back:
  for fine: Bool
  for +why: String
  for +world: W.World
  for +lk: Rel.Lock
  for el: {Rel.lock.plan(lk) == U.plan.plain(fine, why, world) : P.Plan}
  {Rd.ran.still(U.step.plain(fine, why, world), lk) == Rel.lock.plan(lk) : P.Plan}

def step_back(fine, why, world, lk, el):
  match fine:
    case True{}:
      step_own(P.step(world), world, Ran.lock_step_runs_plan(U.Alone{}, world), lk, el)
    case False{}:
      Equal.sym(P.Plan, Rel.lock.plan(lk), U.refused(why), el)

# and a lock of any kind that upgrades nothing
law step_lock:
  for up: Bool
  for +back: U.Back
  for +world: W.World
  for +eu: {W.args.upgrade(world) == up : Bool}
  {Rd.ran.on(up, U.step(back, world), Rel.Lock{back, world}) == Rel.lock.plan(Rel.Lock{back, world}) : P.Plan}

def step_lock(up, back, world, eu):
  match up:
    case True{}:
      {==}
    case False{}:
      match back:
        case U.Alone{}:
          step_own(P.step(world), world, Ran.lock_step_runs_plan(U.Alone{}, world), Rel.Lock{U.Alone{}, world}, {==})
        case U.Back{+book, +spec, +fs, +lock}:
          +why = Mv.stale.world(lock, world)
          +here : Rel.Lock = Rel.Lock{U.Back{book, spec, fs, lock}, world}
          +el : {Rel.lock.plan(here) == U.plan.plain(String.is_empty(why), why, world) : P.Plan} =
            Equal.cong(Bool, P.Plan, b => U.plan.at(b, U.Back{book, spec, fs, lock}, world),
              W.args.upgrade(world), False{}, eu)
          %Equal.sym(Bool, W.args.upgrade(world), False{}, eu)
            : {Rd.ran.still(U.step.plain(String.is_empty(U.stale.at(_, lock, world)), U.stale.at(_, lock, world),
                  U.world.at(_, book, fs, lock, world)), here) == Rel.lock.plan(here) : P.Plan}
          step_back(String.is_empty(why), why, world, here, el)

def Laws.step_plan_is_the_plan(lk):
  match lk:
    case Rel.Stop{_why}:
      {==}
    case Rel.Lock{+back, +world}:
      step_lock(W.args.upgrade(world), back, world, {==})

def Laws.add_round_as_run(ws, at):
  match at:
    case Rd.Open{_world, _next}:
      {==}
    case Rd.Locking{+edit, +moves, +hash, +lk}:
      Equal.cong(P.Plan, AR.Next,
        p => AR.next.asks(R.asks(Rel.lock.step(lk)), _u => Rd.joined.on(ws, edit, moves, hash, lk, p)),
        Rd.ran.plan(Rel.lock.step(lk), lk), Rel.lock.plan(lk), Laws.step_plan_is_the_plan(lk))

def Laws.remove_round_as_run(ws, at):
  match at:
    case Rd.Refused{_pl}:
      {==}
    case Rd.Relocking{+edit, +lk}:
      Equal.cong(P.Plan, RR.Next,
        p => RR.next.asks(R.asks(Rel.lock.step(lk)), _u => Rd.left.on(ws, edit, p)),
        Rd.ran.plan(Rel.lock.step(lk), lk), Rel.lock.plan(lk), Laws.step_plan_is_the_plan(lk))

# ---------------------------------------------------------------------------
# the lock's rounds

# LAW: the lock the rounds begin with asks what the whole one asks
law begun_step:
  for lk: Rel.Lock
  for +rs: List<&2, W.Reply>
  {Rel.lock.step(Rd.heard(Rd.begun(lk), rs)) == Rel.lock.step(Rd.heard(lk, rs)) : P.Step}

def begun_step(lk, rs):
  match lk:
    case Rel.Lock{+back, +world}:
      L1.begun_steps_same(back, world, rs, [])
    case Rel.Stop{_why}:
      {==}

# LAW: and makes its plan
law begun_plan:
  for lk: Rel.Lock
  for +rs: List<&2, W.Reply>
  {Rel.lock.plan(Rd.heard(Rd.begun(lk), rs)) == Rel.lock.plan(Rd.heard(lk, rs)) : P.Plan}

def begun_plan(lk, rs):
  match lk:
    case Rel.Lock{+back, +world}:
      L1.begun_plan_same(back, world, rs, [])
    case Rel.Stop{_why}:
      {==}

# LAW: and records its packages
law begun_packs:
  for lk: Rel.Lock
  for +rs: List<&2, W.Reply>
  {Rel.lock.packs(Rd.heard(Rd.begun(lk), rs)) == Rel.lock.packs(Rd.heard(lk, rs)) : List<&2, L.Pack>}

def begun_packs(lk, rs):
  match lk:
    case Rel.Lock{+back, +world}:
      L1.begun_packs_same(back, world, rs, [])
    case Rel.Stop{_why}:
      {==}

# LAW: so a round over it is the round over the whole one
law begun_round:
  for +ws: Rel.Ws
  for +edit: P.Plan
  for +moves: List<&2, P.Effect>
  for +hash: String
  for +lk: Rel.Lock
  for +rs: List<&2, W.Reply>
  {Rd.round(ws, Rd.Locking{edit, moves, hash, Rd.heard(Rd.begun(lk), rs)})
    == Rd.round(ws, Rd.Locking{edit, moves, hash, Rd.heard(lk, rs)}) : AR.Next}

def begun_round(ws, edit, moves, hash, lk, rs):
  +all = Rd.heard(lk, rs)
  +few = Rd.heard(Rd.begun(lk), rs)
  %begun_step(lk, rs)
    : {Rd.round(ws, Rd.Locking{edit, moves, hash, few}) == AR.next.asks(R.asks(_), _u =>
        R.join(edit, Rd.placed(ws, Rel.lock.plan(all)), List.append(&2, P.Effect, moves,
          AR.notes.of(AR.held(Rel.lock.packs(all), hash), hash)), AR.tail())) : AR.Next}
  %begun_plan(lk, rs)
    : {Rd.round(ws, Rd.Locking{edit, moves, hash, few}) == AR.next.asks(R.asks(Rel.lock.step(few)), _u =>
        R.join(edit, Rd.placed(ws, _), List.append(&2, P.Effect, moves,
          AR.notes.of(AR.held(Rel.lock.packs(all), hash), hash)), AR.tail())) : AR.Next}
  %begun_packs(lk, rs)
    : {Rd.round(ws, Rd.Locking{edit, moves, hash, few}) == AR.next.asks(R.asks(Rel.lock.step(few)), _u =>
        R.join(edit, Rd.placed(ws, Rel.lock.plan(few)), List.append(&2, P.Effect, moves,
          AR.notes.of(AR.held(_, hash), hash)), AR.tail())) : AR.Next}
  {==}

# LAW: answers heard by the lock join the ones it was made with
law joint_heard:
  for jj: J.Joint
  for +at: String
  for +book: Book.Book
  for +spec: WS.Spec
  for +fs: List<&2, J.Found>
  for +listing: W.Listing
  for +lock: String
  for +xs: List<&2, W.Reply>
  for +rs: List<&2, W.Reply>
  {Rd.heard(Rel.lock.joint(jj, at, book, spec, fs, listing, lock, xs), rs)
    == Rel.lock.joint(jj, at, book, spec, fs, listing, lock, List.append(&2, W.Reply, xs, rs)) : Rel.Lock}

def joint_heard(jj, at, book, spec, fs, listing, lock, xs, rs):
  match jj:
    case J.Lone{}:
      {==}
    case J.Clash{_why}:
      {==}
    case J.Joint{+mm}:
      +seeds = J.seeds(J.Joint{mm}, J.tree(fs, J.files(listing)))
      %Str.list_append_assoc(W.Reply, seeds, xs, rs)
        : {Rd.heard(Rel.lock.joint(J.Joint{mm}, at, book, spec, fs, listing, lock, xs), rs)
          == Rel.Lock{U.Back{book, spec, fs, lock},
            Rel.world(at, Some{Book.alone(Rend.show(mm))}, listing, _)} : Rel.Lock}
      {==}

# LAW: whatever the root's ledger reads as
law read_heard:
  for rd: WS.Read
  for +at: String
  for +book: Book.Book
  for +fs: List<&2, J.Found>
  for +listing: W.Listing
  for +lock: String
  for +xs: List<&2, W.Reply>
  for +rs: List<&2, W.Reply>
  {Rd.heard(Rel.lock.read(rd, at, book, fs, listing, lock, xs), rs)
    == Rel.lock.read(rd, at, book, fs, listing, lock, List.append(&2, W.Reply, xs, rs)) : Rel.Lock}

def read_heard(rd, at, book, fs, listing, lock, xs, rs):
  match rd:
    case WS.Lone{}:
      {==}
    case WS.Bad{_why}:
      {==}
    case WS.Root{+spec}:
      joint_heard(J.joint(book, fs, J.files(listing)), at, book, spec, fs, listing, lock, xs, rs)

# LAW: so for the root's lock over any ledgers
law lock_heard:
  for lg: Rel.Ledgers
  for root: Rel.Rooted
  for +xs: List<&2, W.Reply>
  for +rs: List<&2, W.Reply>
  {Rd.heard(Rel.lock.of(lg, root, xs), rs) == Rel.lock.of(lg, root, List.append(&2, W.Reply, xs, rs))
    : Rel.Lock}

def lock_heard(lg, root, xs, rs):
  match lg:
    case Rel.Ledgers{+book, +fs}:
      match root:
        case Rel.Rooted{+at, _rel, _book, _found, +listing, +lock}:
          read_heard(WS.spec.of(Book.text(book)), at, book, fs, listing, lock, xs, rs)

# ---------------------------------------------------------------------------
# the add, once it is planned

# what `ez add` does next once its own plan is made, wherever it runs
def made(ws: Rel.Ws, refused: Bool, +world: AR.World) -> AR.Next:
  match ws:
    case Rel.Own{}:
      AR.next.made(refused, world)
    case Rel.Inside{+root}:
      Rel.add.next.made(refused, root, world)

# what it does next by its own step
def stepped(ws: Rel.Ws, nx: AP.Next, +world: AR.World) -> AR.Next:
  match ws:
    case Rel.Own{}:
      AR.next.add(nx, world)
    case Rel.Inside{+root}:
      Rel.add.next.add(nx, root, world)

# LAW: the rounds begin from the add's own lock, though they make the joint
# ledger it needs once (laws/WorkspaceAddJoinedOnce.bend)
law locking_made:
  for +root: Rel.Rooted
  for +aw: A.World
  for +listing: W.Listing
  for +locks: List<&2, W.Reply>
  {Rd.locking(Rel.Inside{root}, AR.did(aw), AR.World{aw, listing, locks})
    == Rd.Locking{Rel.add.edit(root, aw), Rel.add.moves(root, aw), AR.added(aw),
      Rd.begun(Rel.lock.of(Rel.add.ledgers(root, aw), Rel.rooted.moved(root, Rel.add.swaps(root, aw)),
        List.append(&2, W.Reply, AR.seeds(aw), locks)))} : Rd.At}

def locking_made(root, aw, _listing, locks):
  +lg = Rel.add.ledgers(root, aw)
  +own = AR.swaps(aw)
  +ch = Rel.add.change(root, aw)
  +xs = List.append(&2, W.Reply, AR.seeds(aw), locks)
  +tn = Rel.add.turned(root, own, ch, lg)
  +was = Rel.add.own(root, aw)
  %J1.turned_moves(root, own, ch, lg)
    : {Rd.locking(Rel.Inside{root}, AR.did(aw), AR.World{aw, _listing, locks})
      == Rd.Locking{Rel.add.edit(root, aw), Rel.add.moves.of(root, was, lg, _, AR.dep(aw)), AR.added(aw),
        Rd.begun(Rel.lock.of(lg, Rel.rooted.moved(root, _), xs))} : Rd.At}
  %J1.turned_locks(root, own, ch, lg, Rel.rooted.moved(root, Rel.turned.swaps(tn)), xs)
    : {Rd.locking(Rel.Inside{root}, AR.did(aw), AR.World{aw, _listing, locks})
      == Rd.Locking{Rel.add.edit(root, aw), Rel.add.moves.of(root, was, lg, Rel.turned.swaps(tn), AR.dep(aw)),
        AR.added(aw), Rd.begun(_)} : Rd.At}
  {==}

# LAW: the lock after an add takes the add's step, with every answer it has
# been given since
law locking_round:
  for ws: Rel.Ws
  for +aw: A.World
  for +listing: W.Listing
  for +locks: List<&2, W.Reply>
  for +rs: List<&2, W.Reply>
  {Rd.round(ws, Rd.more.lock(Rd.locking(ws, AR.did(aw), AR.World{aw, listing, locks}), rs))
    == made(ws, False{}, AR.World{aw, listing, List.append(&2, W.Reply, locks, rs)}) : AR.Next}

def locking_round(ws, aw, listing, locks, rs):
  match ws:
    case Rel.Own{}:
      +ss = AR.swaps(aw)
      +led = R.ledger(AP.command(aw), AR.left(aw), A.ledger(aw))
      %Str.list_append_assoc(W.Reply, AR.seeds(aw), locks, rs)
        : {Rd.round(Rel.Own{}, Rd.more.lock(Rd.locking(Rel.Own{}, AR.did(aw), AR.World{aw, listing, locks}), rs))
          == Rd.round(Rel.Own{}, Rd.Locking{AP.command(aw), Mvs.writes(ss, listing, AR.dep(aw)), AR.added(aw),
            Rel.Lock{U.Alone{}, R.world(A.here(aw), led, Mvs.listing(ss, listing), _)}}) : AR.Next}
      begun_round(Rel.Own{}, AP.command(aw), Mvs.writes(ss, listing, AR.dep(aw)), AR.added(aw),
        Rel.Lock{U.Alone{}, R.world(A.here(aw), led, Mvs.listing(ss, listing),
          List.append(&2, W.Reply, AR.seeds(aw), locks))}, rs)
    case Rel.Inside{+root}:
      +lg = Rel.add.ledgers(root, aw)
      +rt = Rel.rooted.moved(root, Rel.add.swaps(root, aw))
      +xs = List.append(&2, W.Reply, AR.seeds(aw), locks)
      +edit = Rel.add.edit(root, aw)
      +moves = Rel.add.moves(root, aw)
      %Equal.sym(Rd.At, Rd.locking(Rel.Inside{root}, AR.did(aw), AR.World{aw, listing, locks}),
          Rd.Locking{edit, moves, AR.added(aw), Rd.begun(Rel.lock.of(lg, rt, xs))}, locking_made(root, aw,
            listing, locks))
        : {Rd.round(Rel.Inside{root}, Rd.more.lock(_, rs))
          == made(Rel.Inside{root}, False{}, AR.World{aw, listing, List.append(&2, W.Reply, locks, rs)}) : AR.Next}
      %Str.list_append_assoc(W.Reply, AR.seeds(aw), locks, rs)
        : {Rd.round(Rel.Inside{root}, Rd.more.lock(Rd.Locking{edit, moves, AR.added(aw),
          Rd.begun(Rel.lock.of(lg, rt, xs))}, rs))
          == Rd.round(Rel.Inside{root}, Rd.Locking{edit, moves, AR.added(aw), Rel.lock.of(lg, rt, _)}) : AR.Next}
      %lock_heard(lg, rt, xs, rs)
        : {Rd.round(Rel.Inside{root}, Rd.more.lock(Rd.Locking{edit, moves, AR.added(aw),
          Rd.begun(Rel.lock.of(lg, rt, xs))}, rs))
          == Rd.round(Rel.Inside{root}, Rd.Locking{edit, moves, AR.added(aw), _}) : AR.Next}
      begun_round(Rel.Inside{root}, edit, moves, AR.added(aw), Rel.lock.of(lg, rt, xs), rs)

# LAW: a command's own plan ends as it did once a workspace runs it
law edit_outcome:
  for root: Rel.Rooted
  for pl: P.Plan
  {R.outcome(Rel.edit(root, pl)) == R.outcome(pl) : P.Outcome}

def edit_outcome(root, pl):
  match root:
    case Rel.Rooted{_at, rel, _book, _found, _listing, _lock}:
      match rel:
        case []:
          match pl:
            case P.Plan{_es, _o}:
              {==}
        case _hd <> _tl:
          {==}

# LAW: and refuses when it did
law edit_refuses:
  for root: Rel.Rooted
  for pl: P.Plan
  {R.refuses(Rel.edit(root, pl)) == R.refuses(pl) : Bool}

def edit_refuses(root, pl):
  match root:
    case Rel.Rooted{_at, rel, _book, _found, _listing, _lock}:
      match rel:
        case []:
          match pl:
            case P.Plan{_es, o}:
              match o:
                case P.Success{}:
                  {==}
                case P.Refused{_why}:
                  {==}
        case _hd <> _tl:
          {==}

# LAW: an add whose own plan refuses ends on that refusal
law refused_round:
  for ws: Rel.Ws
  for +aw: A.World
  for +listing: W.Listing
  for +locks: List<&2, W.Reply>
  for r: {R.refuses(AP.command(aw)) == True{} : Bool}
  {AR.Planned{P.Plan{[], P.Refused{P.why(R.outcome(AP.command(aw)))}}}
    == made(ws, True{}, AR.World{aw, listing, locks}) : AR.Next}

def refused_round(ws, aw, listing, locks, r):
  match ws:
    case Rel.Own{}:
      +w : AR.World = AR.World{aw, listing, locks}
      %Equal.sym(Bool, R.refuses(AP.command(aw)), True{}, r)
        : {AR.Planned{P.Plan{[], P.Refused{P.why(R.outcome(AP.command(aw)))}}}
          == AR.Planned{R.join.edit(_, AP.command(aw), AR.lock(w),
            List.append(&2, P.Effect, AR.moves(w), AR.notes(w)), AR.tail())} : AR.Next}
      {==}
    case Rel.Inside{+root}:
      +w : AR.World = AR.World{aw, listing, locks}
      +edit = Rel.add.edit(root, aw)
      +lk = Rel.add.lock(root, w)
      +lock = Rel.at.plan(Rel.rooted.at(root), Rel.lock.plan(lk))
      +notes = List.append(&2, P.Effect, Rel.add.moves(root, aw), Rel.add.notes(lk, aw))
      %Equal.sym(Bool, R.refuses(edit), R.refuses(AP.command(aw)), edit_refuses(root, AP.command(aw)))
        : {AR.Planned{P.Plan{[], P.Refused{P.why(R.outcome(AP.command(aw)))}}}
          == AR.Planned{R.join.edit(_, edit, lock, notes, AR.tail())} : AR.Next}
      %Equal.sym(Bool, R.refuses(AP.command(aw)), True{}, r)
        : {AR.Planned{P.Plan{[], P.Refused{P.why(R.outcome(AP.command(aw)))}}}
          == AR.Planned{R.join.edit(_, edit, lock, notes, AR.tail())} : AR.Next}
      %Equal.sym(P.Outcome, R.outcome(edit), R.outcome(AP.command(aw)), edit_outcome(root, AP.command(aw)))
        : {AR.Planned{P.Plan{[], P.Refused{P.why(R.outcome(AP.command(aw)))}}}
          == AR.Planned{P.Plan{[], P.Refused{P.why(_)}}} : AR.Next}
      {==}

# LAW: once the add is planned, a round is its step, refused or not
law ready_round:
  for refused: Bool
  for ws: Rel.Ws
  for +aw: A.World
  for +listing: W.Listing
  for +locks: List<&2, W.Reply>
  for +rs: List<&2, W.Reply>
  for r: {R.refuses(AP.command(aw)) == refused : Bool}
  {Rd.round(ws, Rd.more.lock(Rd.ready.at(refused, ws, AR.did(aw), AR.World{aw, listing, locks}), rs))
    == made(ws, refused, AR.World{aw, listing, List.append(&2, W.Reply, locks, rs)}) : AR.Next}

def ready_round(refused, ws, aw, listing, locks, rs, r):
  match refused:
    case True{}:
      refused_round(ws, aw, listing, List.append(&2, W.Reply, locks, rs), r)
    case False{}:
      locking_round(ws, aw, listing, locks, rs)

# LAW: the add's step on a plan made is the step once it is known whether it
# refuses
law stepped_made:
  for ws: Rel.Ws
  for pl: P.Plan
  for +w: AR.World
  {made(ws, R.refuses(pl), w) == stepped(ws, AP.Planned{pl}, w) : AR.Next}

def stepped_made(ws, _pl, _w):
  match ws:
    case Rel.Own{}:
      {==}
    case Rel.Inside{_root}:
      {==}

# LAW: so whenever what is kept is what the add decided
law kept_round:
  for +ws: Rel.Ws
  for +aw: A.World
  for +listing: W.Listing
  for +locks: List<&2, W.Reply>
  for +rs: List<&2, W.Reply>
  for +did: AR.Did
  for same: {AR.did(aw) == did : AR.Did}
  {Rd.round(ws, Rd.more.lock(Rd.ready(ws, did, AR.World{aw, listing, locks}), rs))
    == stepped(ws, AP.Planned{AP.command(aw)}, AR.World{aw, listing, List.append(&2, W.Reply, locks, rs)})
    : AR.Next}

def kept_round(ws, aw, listing, locks, rs, _did, same):
  +w : AR.World = AR.World{aw, listing, List.append(&2, W.Reply, locks, rs)}
  %same : {Rd.round(ws, Rd.more.lock(Rd.ready(ws, _, AR.World{aw, listing, locks}), rs))
    == stepped(ws, AP.Planned{AP.command(aw)}, w) : AR.Next}
  %stepped_made(ws, AP.command(aw), w)
    : {Rd.round(ws, Rd.more.lock(Rd.ready(ws, AR.did(aw), AR.World{aw, listing, locks}), rs)) == _ : AR.Next}
  ready_round(R.refuses(AP.command(aw)), ws, aw, listing, locks, rs, {==})

# LAW: a plan known by another name refuses under both
law refuses_as:
  for +aw: A.World
  for +pl: P.Plan
  for c: {AP.command(aw) == pl : P.Plan}
  for r: {R.refuses(pl) == True{} : Bool}
  {R.refuses(AP.command(aw)) == True{} : Bool}

def refuses_as(aw, pl, c, r):
  %Equal.sym(P.Plan, AP.command(aw), pl, c) : {R.refuses(_) == True{} : Bool}
  r

# LAW: and an add whose own plan refuses ends as its step does
law ended_round:
  for +ws: Rel.Ws
  for +aw: A.World
  for +listing: W.Listing
  for +locks: List<&2, W.Reply>
  for +pl: P.Plan
  for +c: {AP.command(aw) == pl : P.Plan}
  for +r: {R.refuses(pl) == True{} : Bool}
  {AR.Planned{P.Plan{[], P.Refused{P.why(R.outcome(pl))}}}
    == stepped(ws, AP.Planned{pl}, AR.World{aw, listing, locks}) : AR.Next}

def ended_round(ws, aw, listing, locks, pl, c, r):
  +w : AR.World = AR.World{aw, listing, locks}
  %stepped_made(ws, pl, w)
    : {AR.Planned{P.Plan{[], P.Refused{P.why(R.outcome(pl))}}} == _ : AR.Next}
  %Equal.sym(Bool, R.refuses(pl), True{}, r)
    : {AR.Planned{P.Plan{[], P.Refused{P.why(R.outcome(pl))}}} == made(ws, _, w) : AR.Next}
  %c : {AR.Planned{P.Plan{[], P.Refused{P.why(R.outcome(_))}}} == made(ws, True{}, w) : AR.Next}
  refused_round(ws, aw, listing, locks, refuses_as(aw, pl, c, r))

# ---------------------------------------------------------------------------
# what is kept is what the add decided

# LAW: the plan of a git package's add, by where its World stands
law git_command:
  for +aw: A.World
  for +verdict: AP.Verdict
  for named: {A.named(aw) == False{} : Bool}
  for stands: {AP.decide(aw) == verdict : AP.Verdict}
  {AP.command(aw) == AP.plan.v(verdict, aw) : P.Plan}

def git_command(aw, verdict, named, stands):
  %Equal.sym(Bool, A.named(aw), False{}, named) : {AP.command.of(_, aw) == AP.plan.v(verdict, aw) : P.Plan}
  %Equal.sym(AP.Verdict, AP.decide(aw), verdict, stands)
    : {AP.plan.v(_, aw) == AP.plan.v(verdict, aw) : P.Plan}
  {==}

def Laws.one_walk_decides(aw, named, stands):
  +once = AR.did.git(AP.walked(aw), aw)
  %Equal.sym(P.Plan, AP.command(aw), AP.plan.v(AP.Go{}, aw), git_command(aw, AP.Go{}, named, stands))
    : {AR.Did{_, AR.dep(aw), AR.added(aw), AR.seeds(aw)} == once : AR.Did}
  %Equal.sym(Bool, A.named(aw), False{}, named)
    : {AR.Did{AP.plan.v(AP.Go{}, aw), AR.dep.of(_, aw), AR.added.of(_, aw), AR.seeds.of(_, aw)} == once : AR.Did}
  {==}

# LAW: the plan of a hub package's add, by where its World stands
law hub_command:
  for +aw: A.World
  for +verdict: H.Verdict
  for named: {A.named(aw) == True{} : Bool}
  for stands: {H.decide(aw) == verdict : H.Verdict}
  {AP.command(aw) == H.plan.v(verdict, aw) : P.Plan}

def hub_command(aw, verdict, named, stands):
  %Equal.sym(Bool, A.named(aw), True{}, named) : {AP.command.of(_, aw) == H.plan.v(verdict, aw) : P.Plan}
  %Equal.sym(H.Verdict, H.decide(aw), verdict, stands)
    : {H.plan.v(_, aw) == H.plan.v(verdict, aw) : P.Plan}
  {==}

def Laws.one_answer_decides(aw, hash, fs, ss, named, stands):
  +once = AR.did.hub(hash, fs, ss, aw)
  +go : H.Verdict = H.Go{hash, fs, ss}
  %Equal.sym(P.Plan, AP.command(aw), H.plan.v(go, aw), hub_command(aw, go, named, stands))
    : {AR.Did{_, AR.dep(aw), AR.added(aw), AR.seeds(aw)} == once : AR.Did}
  %Equal.sym(Bool, A.named(aw), True{}, named)
    : {AR.Did{H.plan.v(go, aw), AR.dep.of(_, aw), AR.added.of(_, aw), AR.seeds.of(_, aw)} == once : AR.Did}
  %Equal.sym(H.Verdict, H.decide(aw), go, stands)
    : {AR.Did{H.plan.v(go, aw), H.dep.of(H.verdict.hash(_), H.verdict.files(_), aw), H.verdict.hash(_), A.hubs(aw)}
      == once : AR.Did}
  {==}

# ---------------------------------------------------------------------------
# where the add stands

# LAW: an add of a git package takes its step, wherever its World stands
law git_settled:
  for verdict: AP.Verdict
  for +ws: Rel.Ws
  for +aw: A.World
  for +listing: W.Listing
  for +locks: List<&2, W.Reply>
  for +rs: List<&2, W.Reply>
  for +named: {A.named(aw) == False{} : Bool}
  for +stands: {AP.decide(aw) == verdict : AP.Verdict}
  {Rd.round(ws, Rd.more.lock(Rd.settle.git(verdict, ws, aw, AR.World{aw, listing, locks}), rs))
    == stepped(ws, AP.next.git(AP.step.v(verdict, aw)), AR.World{aw, listing, List.append(&2, W.Reply, locks, rs)})
    : AR.Next}

def git_settled(verdict, ws, aw, listing, locks, rs, named, stands):
  match verdict:
    case AP.Go{}:
      +once = AR.did.git(AP.walked(aw), aw)
      %git_command(aw, AP.Go{}, named, stands)
        : {Rd.round(ws, Rd.more.lock(Rd.ready(ws, once, AR.World{aw, listing, locks}), rs))
          == stepped(ws, AP.Planned{_}, AR.World{aw, listing, List.append(&2, W.Reply, locks, rs)}) : AR.Next}
      kept_round(ws, aw, listing, locks, rs, once, Laws.one_walk_decides(aw, named, stands))
    case AP.Pending{+qs}:
      match ws:
        case Rel.Own{}:
          {==}
        case Rel.Inside{_root}:
          {==}
    case AP.Stop{+why}:
      ended_round(ws, aw, listing, List.append(&2, W.Reply, locks, rs), AP.plan.v(AP.Stop{why}, aw),
        git_command(aw, AP.Stop{why}, named, stands), {==})

# LAW: a hub package that cannot be added is refused, as its step says
law hub_ended:
  for +ws: Rel.Ws
  for +aw: A.World
  for +listing: W.Listing
  for +locks: List<&2, W.Reply>
  for +verdict: H.Verdict
  for +named: {A.named(aw) == True{} : Bool}
  for +stands: {H.decide(aw) == verdict : H.Verdict}
  for +r: {R.refuses(H.plan.v(verdict, aw)) == True{} : Bool}
  {AR.Planned{P.Plan{[], P.Refused{P.why(R.outcome(H.plan.v(verdict, aw)))}}}
    == stepped(ws, AP.Planned{H.plan(aw)}, AR.World{aw, listing, locks}) : AR.Next}

def hub_ended(ws, aw, listing, locks, verdict, named, stands, r):
  +pl = H.plan.v(verdict, aw)
  %Equal.sym(H.Verdict, H.decide(aw), verdict, stands)
    : {AR.Planned{P.Plan{[], P.Refused{P.why(R.outcome(pl))}}}
      == stepped(ws, AP.Planned{H.plan.v(_, aw)}, AR.World{aw, listing, locks}) : AR.Next}
  ended_round(ws, aw, listing, locks, pl, hub_command(aw, verdict, named, stands), r)

# LAW: an add of a hub package takes its step, wherever its World stands
law hub_settled:
  for verdict: H.Verdict
  for +ws: Rel.Ws
  for +aw: A.World
  for +listing: W.Listing
  for +locks: List<&2, W.Reply>
  for +rs: List<&2, W.Reply>
  for +named: {A.named(aw) == True{} : Bool}
  for +stands: {H.decide(aw) == verdict : H.Verdict}
  {Rd.round(ws, Rd.more.lock(Rd.settle.hub(verdict, ws, aw, AR.World{aw, listing, locks}), rs))
    == stepped(ws, AP.next.hub(H.asks.v(verdict), aw), AR.World{aw, listing, List.append(&2, W.Reply, locks, rs)})
    : AR.Next}

def hub_settled(verdict, ws, aw, listing, locks, rs, named, stands):
  match verdict:
    case H.Go{+hash, +fs, +ss}:
      +once = AR.did.hub(hash, fs, ss, aw)
      +w : AR.World = AR.World{aw, listing, List.append(&2, W.Reply, locks, rs)}
      +go : H.Verdict = H.Go{hash, fs, ss}
      %Equal.sym(H.Verdict, H.decide(aw), go, stands)
        : {Rd.round(ws, Rd.more.lock(Rd.ready(ws, once, AR.World{aw, listing, locks}), rs))
          == stepped(ws, AP.Planned{H.plan.v(_, aw)}, w) : AR.Next}
      %hub_command(aw, go, named, stands)
        : {Rd.round(ws, Rd.more.lock(Rd.ready(ws, once, AR.World{aw, listing, locks}), rs))
          == stepped(ws, AP.Planned{_}, w) : AR.Next}
      kept_round(ws, aw, listing, locks, rs, once, Laws.one_answer_decides(aw, hash, fs, ss, named, stands))
    case H.Pending{asks}:
      match asks:
        case []:
          hub_ended(ws, aw, listing, List.append(&2, W.Reply, locks, rs), H.Pending{[]}, named, stands, {==})
        case _hd <> _tl:
          match ws:
            case Rel.Own{}:
              {==}
            case Rel.Inside{_root}:
              {==}
    case H.Stop{+why}:
      hub_ended(ws, aw, listing, List.append(&2, W.Reply, locks, rs), H.Stop{why}, named, stands, {==})

# LAW: so an add of either
law named_settled:
  for name: Bool
  for +ws: Rel.Ws
  for +aw: A.World
  for +listing: W.Listing
  for +locks: List<&2, W.Reply>
  for +rs: List<&2, W.Reply>
  for +named: {A.named(aw) == name : Bool}
  {Rd.round(ws, Rd.more.lock(Rd.settle.of(name, ws, aw, AR.World{aw, listing, locks}), rs))
    == stepped(ws, AP.next.of(name, aw), AR.World{aw, listing, List.append(&2, W.Reply, locks, rs)}) : AR.Next}

def named_settled(name, ws, aw, listing, locks, rs, named):
  match name:
    case True{}:
      hub_settled(H.decide(aw), ws, aw, listing, locks, rs, named, {==})
    case False{}:
      git_settled(AP.decide(aw), ws, aw, listing, locks, rs, named, {==})

# LAW: the add's step is its own planner's, then the lock's
law next_stepped:
  for ws: Rel.Ws
  for +aw: A.World
  for +listing: W.Listing
  for +locks: List<&2, W.Reply>
  {stepped(ws, AP.next(aw), AR.World{aw, listing, locks}) == Rel.add.next(ws, AR.World{aw, listing, locks})
    : AR.Next}

def next_stepped(ws, _aw, _listing, _locks):
  match ws:
    case Rel.Own{}:
      {==}
    case Rel.Inside{_root}:
      {==}

def Laws.round_is_add_step(ws, world, rs):
  match world:
    case AR.World{+aw, +listing, +locks}:
      %next_stepped(ws, aw, listing, List.append(&2, W.Reply, locks, rs))
        : {Rd.round(ws, Rd.more.lock(Rd.settle(ws, AR.World{aw, listing, locks}), rs)) == _ : AR.Next}
      named_settled(A.named(aw), ws, aw, listing, locks, rs, {==})

# ---------------------------------------------------------------------------
# the answers

def Laws.lock_rounds_add_up(at, xs, ys):
  match at:
    case Rd.Open{_world, _next}:
      {==}
    case Rd.Locking{+edit, +moves, +hash, lk}:
      match lk:
        case Rel.Stop{_why}:
          {==}
        case Rel.Lock{+back, world}:
          match world:
            case W.World{+args, +ledger, +listing, +replies, +ups}:
              +us = List.append(&2, Up.Reply, ups, [])
              %Str.list_append_assoc(W.Reply, replies, xs, ys)
                : {Rd.Locking{edit, moves, hash, Rel.Lock{back, W.World{args, ledger, listing,
                    List.append(&2, W.Reply, List.append(&2, W.Reply, replies, xs), ys),
                    List.append(&2, Up.Reply, us, [])}}}
                  == Rd.Locking{edit, moves, hash, Rel.Lock{back, W.World{args, ledger, listing, _, us}}} : Rd.At}
              %Equal.sym(List<&2, Up.Reply>, List.append(&2, Up.Reply, us, []), us, Str.list_append_nil(Up.Reply, us))
                : {Rd.Locking{edit, moves, hash, Rel.Lock{back, W.World{args, ledger, listing,
                    List.append(&2, W.Reply, List.append(&2, W.Reply, replies, xs), ys), _}}}
                  == Rd.Locking{edit, moves, hash, Rel.Lock{back, W.World{args, ledger, listing,
                    List.append(&2, W.Reply, List.append(&2, W.Reply, replies, xs), ys), us}}} : Rd.At}
              {==}

# the World an add that still asks was read from, `other` once it does not
def seen(at: Rd.At, other: AR.World) -> AR.World:
  match at:
    case Rd.Open{world, _next}:
      world
    case Rd.Locking{_edit, _moves, _hash, _lk}:
      other

# LAW: an add once planned keeps no World, and one that refuses keeps its own
law ready_seen:
  for refused: Bool
  for ws: Rel.Ws
  for +did: AR.Did
  for +world: AR.World
  {seen(Rd.ready.at(refused, ws, did, world), world) == world : AR.World}

def ready_seen(refused, ws, did, world):
  match refused:
    case True{}:
      match did:
        case AR.Did{_command, _dep, _hash, _seeds}:
          {==}
    case False{}:
      match ws:
        case Rel.Own{}:
          match did:
            case AR.Did{_command, _dep, _hash, _seeds}:
              match world:
                case AR.World{_aw, _listing, _locks}:
                  {==}
        case Rel.Inside{_root}:
          match did:
            case AR.Did{_command, _dep, _hash, _seeds}:
              match world:
                case AR.World{_aw, _listing, _locks}:
                  {==}

# LAW: whatever it decided
law did_seen:
  for ws: Rel.Ws
  for did: AR.Did
  for +world: AR.World
  {seen(Rd.ready(ws, did, world), world) == world : AR.World}

def did_seen(ws, did, world):
  match did:
    case AR.Did{+command, +dep, +hash, +seeds}:
      ready_seen(R.refuses(command), ws, AR.Did{command, dep, hash, seeds}, world)

# LAW: so for a git package
law git_seen:
  for verdict: AP.Verdict
  for ws: Rel.Ws
  for +aw: A.World
  for +world: AR.World
  {seen(Rd.settle.git(verdict, ws, aw, world), world) == world : AR.World}

def git_seen(verdict, ws, aw, world):
  match verdict:
    case AP.Go{}:
      did_seen(ws, AR.did.git(AP.walked(aw), aw), world)
    case AP.Pending{_qs}:
      {==}
    case AP.Stop{_why}:
      {==}

# LAW: and for a hub package
law hub_seen:
  for verdict: H.Verdict
  for ws: Rel.Ws
  for +aw: A.World
  for +world: AR.World
  {seen(Rd.settle.hub(verdict, ws, aw, world), world) == world : AR.World}

def hub_seen(verdict, ws, aw, world):
  match verdict:
    case H.Go{hash, fs, ss}:
      did_seen(ws, AR.did.hub(hash, fs, ss, aw), world)
    case H.Pending{asks}:
      match asks:
        case []:
          {==}
        case _hd <> _tl:
          {==}
    case H.Stop{_why}:
      {==}

# LAW: and for either
law named_seen:
  for named: Bool
  for ws: Rel.Ws
  for +aw: A.World
  for +world: AR.World
  {seen(Rd.settle.of(named, ws, aw, world), world) == world : AR.World}

def named_seen(named, ws, aw, world):
  match named:
    case True{}:
      hub_seen(H.decide(aw), ws, aw, world)
    case False{}:
      git_seen(AP.decide(aw), ws, aw, world)

# whether a round asks for the package
def asks.package(nx: AR.Next) -> Bool:
  match nx:
    case AR.AskGit{_asks}:
      True{}
    case AR.AskHub{_asks}:
      True{}
    case AR.AskLock{_asks}:
      False{}
    case AR.Planned{_pl}:
      False{}

# LAW: a round of the lock's never does
law lock_asks_no_package:
  for asks: List<&2, W.Ask>
  for pl: Unit -> P.Plan
  for asked: {asks.package(AR.next.asks(asks, pl)) == True{} : Bool}
  {False{} == True{} : Bool}

def lock_asks_no_package(asks, _pl, asked):
  match asks:
    case []:
      asked
    case _hd <> _tl:
      asked

# LAW: so an add that asks git is one that still stands on its World
law git_answers_open:
  for at: Rd.At
  for +ws: Rel.Ws
  for +world: AR.World
  for +rs: List<&2, Up.Reply>
  for asked: {asks.package(Rd.round(ws, at)) == True{} : Bool}
  {Rd.more.git(ws, at, rs) == Rd.settle(ws, AR.more(seen(at, world), rs)) : Rd.At}

def git_answers_open(at, ws, world, rs, asked):
  match at:
    case Rd.Open{_world, _next}:
      {==}
    case Rd.Locking{+edit, +moves, +hash, +lk}:
      +at : Rd.At = Rd.Locking{edit, moves, hash, lk}
      Eq.bit.absurd(&2, {Rd.more.git(ws, at, rs) == Rd.settle(ws, AR.more(world, rs)) : Rd.At},
        lock_asks_no_package(R.asks(Rel.lock.step(lk)), _u => Rd.joined(ws, edit, moves, hash, lk), asked))

# LAW: and so one that asks the hub
law hub_answers_open:
  for at: Rd.At
  for +ws: Rel.Ws
  for +world: AR.World
  for +rs: List<&2, W.Reply>
  for asked: {asks.package(Rd.round(ws, at)) == True{} : Bool}
  {Rd.more.hub(ws, at, rs) == Rd.settle(ws, AR.more.hub(seen(at, world), rs)) : Rd.At}

def hub_answers_open(at, ws, world, rs, asked):
  match at:
    case Rd.Open{_world, _next}:
      {==}
    case Rd.Locking{+edit, +moves, +hash, +lk}:
      +at : Rd.At = Rd.Locking{edit, moves, hash, lk}
      Eq.bit.absurd(&2, {Rd.more.hub(ws, at, rs) == Rd.settle(ws, AR.more.hub(world, rs)) : Rd.At},
        lock_asks_no_package(R.asks(Rel.lock.step(lk)), _u => Rd.joined(ws, edit, moves, hash, lk), asked))

def Laws.git_round_settles(ws, world, asks, rs, asked):
  +at = Rd.settle(ws, world)
  %named_seen(A.named(AR.add(world)), ws, AR.add(world), world)
    : {Rd.more.git(ws, at, rs) == Rd.settle(ws, AR.more(_, rs)) : Rd.At}
  git_answers_open(at, ws, world, rs, Equal.cong(AR.Next, Bool, nx => asks.package(nx), Rd.round(ws, at),
    AR.AskGit{asks}, asked))

def Laws.hub_round_settles(ws, world, asks, rs, asked):
  +at = Rd.settle(ws, world)
  %named_seen(A.named(AR.add(world)), ws, AR.add(world), world)
    : {Rd.more.hub(ws, at, rs) == Rd.settle(ws, AR.more.hub(_, rs)) : Rd.At}
  hub_answers_open(at, ws, world, rs, Equal.cong(AR.Next, Bool, nx => asks.package(nx), Rd.round(ws, at),
    AR.AskHub{asks}, asked))
