# proofs of laws/LockWalksOnceARound.bend
import Base
import ../src/lock/world.bend as W
import ../src/lock/up.bend as Up
import ../src/lock/plan.bend as P
import ../laws/LockWalksOnceARound.bend as Laws
import ./lemmas/LeanWalk.bend as N

# LAW: with the upgrade decided, the questions of the two walks come in turn
law pkgs_first:
  for asks: List<&2, W.Ask>
  for names: List<&2, W.Ask>
  for +nx: Up.Next
  for +world: W.World
  for +listing: W.Listing
  for +replies: List<&2, W.Reply>
  for e: {P.plan(world) == P.plan.of(nx, listing, replies) : P.Plan}
  {P.step.pkgs(asks, names, nx, listing, replies) == Laws.pkgs.first(asks, names, world) : P.Step}

def pkgs_first(asks, names, nx, world, listing, replies, e):
  match asks:
    case _h <> _t:
      {==}
    case []:
      match names:
        case _h <> _t:
          {==}
        case []:
          Equal.cong(P.Plan, P.Step, pl => P.Run{pl}, P.plan.lean(nx, listing, replies), P.plan(world),
            Equal.trans(P.Plan, P.plan.lean(nx, listing, replies), P.plan.of(nx, listing, replies), P.plan(world),
              N.plan_lean(nx, listing, replies),
              Equal.sym(P.Plan, P.plan(world), P.plan.of(nx, listing, replies), e)))

# LAW: and before it is, only the upgrade's are asked
law ups_first:
  for ups: List<&2, Up.Ask>
  for +args: W.Args
  for +nx: Up.Next
  for +world: W.World
  for +listing: W.Listing
  for +replies: List<&2, W.Reply>
  for e: {P.plan(world) == P.plan.of(nx, listing, replies) : P.Plan}
  for eh: {W.args.here(world) == W.here.of(args) : String}
  for ep: {P.wants(world) == P.wants.of(W.here.of(args), nx, listing, replies) : List<&2, W.Ask>}
  for en: {P.wants.names(world) == P.names.wants.of(nx, listing, replies) : List<&2, W.Ask>}
  {P.step.ups(ups, W.here.of(args), nx, listing, replies) == Laws.ups.first(ups, world) : P.Step}

def ups_first(ups, args, nx, world, listing, replies, e, eh, ep, en):
  match ups:
    case +h <> +t:
      Equal.cong(String, P.Step, here => P.Asking{[], P.queries(here, h <> t), []}, W.here.of(args),
        W.args.here(world), Equal.sym(String, W.args.here(world), W.here.of(args), eh))
    case []:
      +here = W.here.of(args)
      %Equal.sym(List<&2, W.Ask>, P.wants(world), P.wants.of(here, nx, listing, replies), ep)
        : {P.step.ups([], here, nx, listing, replies) == Laws.pkgs.first(_, P.wants.names(world), world) : P.Step}
      %Equal.sym(List<&2, W.Ask>, P.wants.names(world), P.names.wants.of(nx, listing, replies), en)
        : {P.step.ups([], here, nx, listing, replies)
          == Laws.pkgs.first(P.wants.of(here, nx, listing, replies), _, world) : P.Step}
      %Equal.sym(P.Step, P.step.ups([], here, nx, listing, replies),
        P.step.pkgs(P.wants.of(here, nx, listing, replies), P.names.wants.of(nx, listing, replies), nx,
          listing, replies), N.step_lean(here, nx, listing, replies))
        : {_ == Laws.pkgs.first(P.wants.of(here, nx, listing, replies), P.names.wants.of(nx, listing, replies), world)
          : P.Step}
      pkgs_first(P.wants.of(here, nx, listing, replies), P.names.wants.of(nx, listing, replies), nx, world,
        listing, replies, e)

def Laws.round_is_the_walks(world):
  match world:
    case W.World{+args, +ledger, +listing, +replies, +ups}:
      +nx = W.next(args, ledger, ups)
      ups_first(Up.next.asks(nx), args, nx, W.World{args, ledger, listing, replies, ups}, listing, replies,
        {==}, {==}, {==}, {==})

def Laws.one_walk_asks_both(world):
  N.open_world(world)

def Laws.lean_walk_decides_alike(world):
  N.decide_lean(W.inputs(world))
