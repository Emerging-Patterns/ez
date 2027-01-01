# The planner's rounds given the names of the files they read are the rounds
# that read them (laws/LockReadsNamesOnce.bend)
import Base
import ../../src/ledger/upgrade.bend as Led
import ../../src/lock/world.bend as W
import ../../src/lock/up.bend as Up
import ../../src/lock/plan.bend as P
import ../../src/lock/heard.bend as H

# names a World holds are its listing's
law own:
  for names: Maybe<&2, P.Fronts>
  for +listing: W.Listing
  for +e: {H.names.held(listing, names) == names : Maybe<&2, P.Fronts>}
  {P.fronts.or(names, listing) == P.fronts(listing) : P.Fronts}

def own(names, listing, e):
  match names:
    case None{}:
      {==}
    case Some{+fr}:
      Equal.sym(P.Fronts, P.fronts(listing), fr,
        Equal.cong(Maybe<&2, P.Fronts>, P.Fronts, m => P.fronts.or(m, listing), Some{P.fronts(listing)}, Some{fr}, e))

# and stay right for the files an upgrade leaves
law moved:
  for held: Maybe<&2, P.Fronts>
  for ss: List<&2, Led.Swap>
  for +listing: W.Listing
  for e: {P.fronts.or(held, listing) == P.fronts(listing) : P.Fronts}
  {P.fronts.or(P.fronts.moved(ss, held), W.listing.moved(ss, listing))
    == P.fronts(W.listing.moved(ss, listing)) : P.Fronts}

def moved(held, ss, listing, e):
  match ss:
    case []:
      e
    case _h <> _t:
      {==}

law planner_open_of:
  for +held: Maybe<&2, P.Fronts>
  for +here: String
  for +nx: Up.Next
  for +listing: W.Listing
  for +replies: List<&2, W.Reply>
  for +e: {P.fronts.or(held, W.listing.moved(Up.next.swaps(nx), listing))
    == P.fronts(W.listing.moved(Up.next.swaps(nx), listing)) : P.Fronts}
  {P.open.of.with(held, here, nx, listing, replies)
    == P.open.of.with(None{}, here, nx, listing, replies) : P.Open}

def planner_open_of(held, here, nx, listing, replies, e):
  %Equal.sym(P.Fronts, P.fronts.or(held, W.listing.moved(Up.next.swaps(nx), listing)),
      P.fronts(W.listing.moved(Up.next.swaps(nx), listing)), e)
    : {P.open.stop.with(_, String.is_empty(Up.next.stop(nx)), here, Up.next.model(nx),
        W.listing.moved(Up.next.swaps(nx), listing), P.lean(P.scan(W.replies.of(nx, replies))))
      == P.open.of.with(None{}, here, nx, listing, replies) : P.Open}
  {==}

law planner_plan:
  for +held: Maybe<&2, P.Fronts>
  for +nx: Up.Next
  for +listing: W.Listing
  for +replies: List<&2, W.Reply>
  for +e: {P.fronts.or(held, W.listing.moved(Up.next.swaps(nx), listing))
    == P.fronts(W.listing.moved(Up.next.swaps(nx), listing)) : P.Fronts}
  {P.plan.lean.with(held, nx, listing, replies)
    == P.plan.lean.with(None{}, nx, listing, replies) : P.Plan}

def planner_plan(held, nx, listing, replies, e):
  %Equal.sym(P.Fronts, P.fronts.or(held, W.listing.moved(Up.next.swaps(nx), listing)),
      P.fronts(W.listing.moved(Up.next.swaps(nx), listing)), e)
    : {P.made(nx, P.fetched(W.replies.of(nx, replies)), W.judged.of(nx, replies),
        P.decide.with(_, W.Inputs{Up.next.model(nx), Up.next.stop(nx), W.listing.moved(Up.next.swaps(nx), listing),
          P.lean(W.judged.of(nx, replies))}))
      == P.plan.lean.with(None{}, nx, listing, replies) : P.Plan}
  {==}

law planner_names:
  for +held: Maybe<&2, P.Fronts>
  for names: List<&2, W.Ask>
  for +nx: Up.Next
  for +listing: W.Listing
  for +replies: List<&2, W.Reply>
  for +e: {P.fronts.or(held, W.listing.moved(Up.next.swaps(nx), listing))
    == P.fronts(W.listing.moved(Up.next.swaps(nx), listing)) : P.Fronts}
  {P.step.names.with(held, names, nx, listing, replies)
    == P.step.names.with(None{}, names, nx, listing, replies) : P.Step}

def planner_names(held, names, nx, listing, replies, e):
  match names:
    case []:
      Equal.cong(P.Plan, P.Step, pl => P.Run{pl}, P.plan.lean.with(held, nx, listing, replies),
        P.plan.lean.with(None{}, nx, listing, replies), planner_plan(held, nx, listing, replies, e))
    case _h <> _t:
      {==}

law planner_pkgs:
  for +held: Maybe<&2, P.Fronts>
  for asks: List<&2, W.Ask>
  for +names: List<&2, W.Ask>
  for +nx: Up.Next
  for +listing: W.Listing
  for +replies: List<&2, W.Reply>
  for +e: {P.fronts.or(held, W.listing.moved(Up.next.swaps(nx), listing))
    == P.fronts(W.listing.moved(Up.next.swaps(nx), listing)) : P.Fronts}
  {P.step.pkgs.with(held, asks, names, nx, listing, replies)
    == P.step.pkgs.with(None{}, asks, names, nx, listing, replies) : P.Step}

def planner_pkgs(held, asks, names, nx, listing, replies, e):
  match asks:
    case []:
      planner_names(held, names, nx, listing, replies, e)
    case _h <> _t:
      {==}

law planner_round:
  for +held: Maybe<&2, P.Fronts>
  for open: P.Open
  for +nx: Up.Next
  for +listing: W.Listing
  for +replies: List<&2, W.Reply>
  for +e: {P.fronts.or(held, W.listing.moved(Up.next.swaps(nx), listing))
    == P.fronts(W.listing.moved(Up.next.swaps(nx), listing)) : P.Fronts}
  {P.step.open.with(held, open, nx, listing, replies)
    == P.step.open.with(None{}, open, nx, listing, replies) : P.Step}

def planner_round(held, open, nx, listing, replies, e):
  match open:
    case P.Open{pkgs, +names}:
      planner_pkgs(held, pkgs, names, nx, listing, replies, e)

law planner_ups:
  for +held: Maybe<&2, P.Fronts>
  for ups: List<&2, Up.Ask>
  for +here: String
  for +nx: Up.Next
  for +listing: W.Listing
  for +replies: List<&2, W.Reply>
  for +e: {P.fronts.or(held, W.listing.moved(Up.next.swaps(nx), listing))
    == P.fronts(W.listing.moved(Up.next.swaps(nx), listing)) : P.Fronts}
  {P.step.ups.with(held, ups, here, nx, listing, replies)
    == P.step.ups(ups, here, nx, listing, replies) : P.Step}

def planner_ups(held, ups, here, nx, listing, replies, e):
  match ups:
    case []:
      %Equal.sym(P.Open, P.open.of.with(held, here, nx, listing, replies),
          P.open.of.with(None{}, here, nx, listing, replies), planner_open_of(held, here, nx, listing, replies, e))
        : {P.step.open.with(held, _, nx, listing, replies) == P.step.ups([], here, nx, listing, replies) : P.Step}
      planner_round(held, P.open.of.with(None{}, here, nx, listing, replies), nx, listing, replies, e)
    case _h <> _t:
      {==}

law heard_open:
  for +held: Maybe<&2, P.Fronts>
  for +here: String
  for +nx: Up.Next
  for +listing: W.Listing
  for +hs: List<&2, H.Heard>
  for +e: {P.fronts.or(held, W.listing.moved(Up.next.swaps(nx), listing))
    == P.fronts(W.listing.moved(Up.next.swaps(nx), listing)) : P.Fronts}
  {H.open.with(held, here, nx, listing, hs)
    == H.open.with(None{}, here, nx, listing, hs) : P.Open}

def heard_open(held, here, nx, listing, hs, e):
  %Equal.sym(P.Fronts, P.fronts.or(held, W.listing.moved(Up.next.swaps(nx), listing)),
      P.fronts(W.listing.moved(Up.next.swaps(nx), listing)), e)
    : {P.open.stop.with(_, String.is_empty(Up.next.stop(nx)), here, Up.next.model(nx),
        W.listing.moved(Up.next.swaps(nx), listing),
        List.append(&2, W.Judged, P.lean(P.scan(H.trees(nx))), H.scan(hs)))
      == H.open.with(None{}, here, nx, listing, hs) : P.Open}
  {==}

law heard_doc:
  for +held: Maybe<&2, P.Fronts>
  for +first: List<&2, W.Judged>
  for +ls: List<&2, W.Judged>
  for +nx: Up.Next
  for +listing: W.Listing
  for +e: {P.fronts.or(held, W.listing.moved(Up.next.swaps(nx), listing))
    == P.fronts(W.listing.moved(Up.next.swaps(nx), listing)) : P.Fronts}
  {H.doc.judged.with(held, nx, listing, first, ls)
    == H.doc.judged.with(None{}, nx, listing, first, ls) : P.Doc}

def heard_doc(held, first, ls, nx, listing, e):
  %Equal.sym(P.Fronts, P.fronts.or(held, W.listing.moved(Up.next.swaps(nx), listing)),
      P.fronts(W.listing.moved(Up.next.swaps(nx), listing)), e)
    : {P.decide.with(_, W.Inputs{Up.next.model(nx), Up.next.stop(nx), W.listing.moved(Up.next.swaps(nx), listing),
        List.append(&2, W.Judged, P.lean(first), ls)})
      == H.doc.judged.with(None{}, nx, listing, first, ls) : P.Doc}
  {==}

law heard_judged:
  for +held: Maybe<&2, P.Fronts>
  for +cs: List<&2, String>
  for +first: List<&2, W.Judged>
  for jd: H.Judged
  for +nx: Up.Next
  for +listing: W.Listing
  for +e: {P.fronts.or(held, W.listing.moved(Up.next.swaps(nx), listing))
    == P.fronts(W.listing.moved(Up.next.swaps(nx), listing)) : P.Fronts}
  {H.plan.judged.with(held, nx, listing, cs, first, jd)
    == H.plan.judged.with(None{}, nx, listing, cs, first, jd) : P.Plan}

def heard_judged(held, cs, first, jd, nx, listing, e):
  match jd:
    case H.Judged{+js, +ls}:
      Equal.cong(P.Doc, P.Plan, d => P.made(nx, cs, List.append(&2, W.Judged, first, js), d),
        H.doc.judged.with(held, nx, listing, first, ls), H.doc.judged.with(None{}, nx, listing, first, ls),
        heard_doc(held, first, ls, nx, listing, e))

law heard_plan:
  for +held: Maybe<&2, P.Fronts>
  for +nx: Up.Next
  for +listing: W.Listing
  for +hs: List<&2, H.Heard>
  for +e: {P.fronts.or(held, W.listing.moved(Up.next.swaps(nx), listing))
    == P.fronts(W.listing.moved(Up.next.swaps(nx), listing)) : P.Fronts}
  {H.plan.with(held, nx, listing, hs)
    == H.plan.with(None{}, nx, listing, hs) : P.Plan}

def heard_plan(held, nx, listing, hs, e):
  heard_judged(held, P.fetched(List.append(&2, W.Reply, H.trees(nx), H.replies(hs))), H.trees.judged(nx),
    H.judge(W.next.origins(nx), W.next.hub(nx), hs), nx, listing, e)

law heard_names:
  for +held: Maybe<&2, P.Fronts>
  for names: List<&2, W.Ask>
  for +nx: Up.Next
  for +listing: W.Listing
  for +hs: List<&2, H.Heard>
  for +e: {P.fronts.or(held, W.listing.moved(Up.next.swaps(nx), listing))
    == P.fronts(W.listing.moved(Up.next.swaps(nx), listing)) : P.Fronts}
  {H.step.names.with(held, names, nx, listing, hs)
    == H.step.names.with(None{}, names, nx, listing, hs) : P.Step}

def heard_names(held, names, nx, listing, hs, e):
  match names:
    case []:
      Equal.cong(P.Plan, P.Step, pl => P.Run{pl}, H.plan.with(held, nx, listing, hs),
        H.plan.with(None{}, nx, listing, hs), heard_plan(held, nx, listing, hs, e))
    case _h <> _t:
      {==}

law heard_pkgs:
  for +held: Maybe<&2, P.Fronts>
  for asks: List<&2, W.Ask>
  for +names: List<&2, W.Ask>
  for +nx: Up.Next
  for +listing: W.Listing
  for +hs: List<&2, H.Heard>
  for +e: {P.fronts.or(held, W.listing.moved(Up.next.swaps(nx), listing))
    == P.fronts(W.listing.moved(Up.next.swaps(nx), listing)) : P.Fronts}
  {H.step.pkgs.with(held, asks, names, nx, listing, hs)
    == H.step.pkgs.with(None{}, asks, names, nx, listing, hs) : P.Step}

def heard_pkgs(held, asks, names, nx, listing, hs, e):
  match asks:
    case []:
      heard_names(held, names, nx, listing, hs, e)
    case _h <> _t:
      {==}

law heard_round:
  for +held: Maybe<&2, P.Fronts>
  for open: P.Open
  for +nx: Up.Next
  for +listing: W.Listing
  for +hs: List<&2, H.Heard>
  for +e: {P.fronts.or(held, W.listing.moved(Up.next.swaps(nx), listing))
    == P.fronts(W.listing.moved(Up.next.swaps(nx), listing)) : P.Fronts}
  {H.step.open.with(held, open, nx, listing, hs)
    == H.step.open.with(None{}, open, nx, listing, hs) : P.Step}

def heard_round(held, open, nx, listing, hs, e):
  match open:
    case P.Open{pkgs, +names}:
      heard_pkgs(held, pkgs, names, nx, listing, hs, e)

law heard_ups:
  for +held: Maybe<&2, P.Fronts>
  for ups: List<&2, Up.Ask>
  for +here: String
  for +nx: Up.Next
  for +listing: W.Listing
  for +hs: List<&2, H.Heard>
  for +e: {P.fronts.or(held, W.listing.moved(Up.next.swaps(nx), listing))
    == P.fronts(W.listing.moved(Up.next.swaps(nx), listing)) : P.Fronts}
  {H.step.ups.with(held, ups, here, nx, listing, hs)
    == H.step.ups(ups, here, nx, listing, hs) : P.Step}

def heard_ups(held, ups, here, nx, listing, hs, e):
  match ups:
    case []:
      %Equal.sym(P.Open, H.open.with(held, here, nx, listing, hs),
          H.open.with(None{}, here, nx, listing, hs), heard_open(held, here, nx, listing, hs, e))
        : {H.step.open.with(held, _, nx, listing, hs) == H.step.ups([], here, nx, listing, hs) : P.Step}
      heard_round(held, H.open.with(None{}, here, nx, listing, hs), nx, listing, hs, e)
    case _h <> _t:
      {==}
