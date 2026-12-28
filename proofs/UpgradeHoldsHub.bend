# proofs of laws/UpgradeHoldsHub.bend
import Base
import ../src/check/eq.bend as Eq
import ../src/ledger/manifest.bend as M
import ../src/ledger/upgrade.bend as U
import ../src/lock/plan.bend as P
import ../src/lock/world.bend as W
import ../src/lock/up.bend as Up
import ../src/add/world.bend as A
import ../laws/UpgradeHoldsHub.bend as Laws
import ./UpgradeOnlyNamedPackage.bend as Named
import ./lemmas/LockPlannerFacts.bend as M2
import ./lemmas/UpgradeKeepsNames.bend as M1

# LAW: and a hub entry is held whether it is chosen or not
law hub_holds:
  for sel: Bool
  for s: M.Source
  for e: {M.source.is_git(s) == False{} : Bool}
  {U.aim(sel, s) == U.Hold{} : U.Aim}

# LAW: a hub source is held, chosen or not, by its name or by its hash
law hub_source_holds:
  for sel: Bool
  for hv: String
  {U.aim(sel, M.Hub{hv}) == U.Hold{} : U.Aim}

def hub_source_holds(sel, _hv):
  match sel:
    case True{}:
      {==}
    case False{}:
      {==}

# LAW: a workspace member's source is held, chosen or not
law member_source_holds:
  for sel: Bool
  for path: String
  for named: String
  {U.aim(sel, M.Member{path, named}) == U.Hold{} : U.Aim}

def member_source_holds(sel, _path, _named):
  match sel:
    case True{}:
      {==}
    case False{}:
      {==}

def hub_holds(sel, s, e):
  match s:
    case M.Hub{hv}:
      hub_source_holds(sel, hv)
    case M.Git{url, rev, tag, root, nar, vend}:
      Eq.bit.absurd2(&2, {U.aim(sel, M.Git{url, rev, tag, root, nar, vend}) == U.Hold{} : U.Aim}, e)
    case M.Member{path, named}:
      member_source_holds(sel, path, named)

# laws/UpgradeHoldsHub.bend. A hub dependency is held whether `--package`
# chose it or not, so the walk leaves the dependency its name finds as it
# was, and so does the model.

law hub_read:
  for +only: String
  for r: M.Read
  for +rs: List<&2, Up.Reply>
  for +n: String
  for pre: {M.source.is_git(M.source.dep(M.dep(r, n))) == False{} : Bool}
  {M.dep(Up.next.model(Up.next(only, r, rs)), n) == M.dep(r, n) : M.Dep}

def hub_read(only, r, rs, n, pre):
  match r:
    case M.Bad{_why}:
      {==}
    case M.Good{m}:
      match m:
        case M.Manifest{+pn, +pe, +pb, +hb, +hbpa, +hbpv, +ods, +ots}:
          M1.next_kept(M.Dep, x => M.dep(x, n), only, rs, pn, pe, pb, hb, hbpa, hbpv, ods, ots,
            M1.find_walk(rs, only, M.hub.or(hb), ods, n,
              hub_holds(U.chosen(only, n), M.source.dep(M.find(ods, n)), pre)))

def Laws.upgrade_holds_hub(w, up, n, pre):
  match w:
    case W.World{args, +ledger, listing, replies, ups}:
      match args:
        case W.Args{on, +only, +here}:
          match on:
            case False{}:
              Eq.bit.absurd(&2,
                  {M.dep(P.ledger.next(W.World{W.Args{False{}, only, here}, ledger, listing, replies, ups}), n)
                == M.dep(W.parsed(ledger), n) : M.Dep}, up)
            case True{}:
              hub_read(only, W.parsed(ledger), ups, n, pre)

# ---------------------------------------------------------------------------
# a tool a hub name pins, the same way

# LAW: one is left as it is, chosen or not
law hub_tool_left:
  for sel: Bool
  for +rs: List<&2, Up.Reply>
  for +tn: String
  for +te: String
  for +tb: String
  for +nv: String
  for named: {String.is_empty(nv) == False{} : Bool}
  {Up.tool.sel(sel, rs, M.Cli{tn, te, tb, M.Hub{nv}}) == Up.Pinned{M.Cli{tn, te, tb, M.Hub{nv}}, False{}, []}
    : Up.Pinned}

def hub_tool_left(sel, _rs, tn, te, tb, nv, named):
  match sel:
    case False{}:
      {==}
    case True{}:
      %Equal.sym(Bool, String.is_empty(nv), False{}, named)
        : {Up.tool.held(_, M.Cli{tn, te, tb, M.Hub{nv}}) == Up.Pinned{M.Cli{tn, te, tb, M.Hub{nv}}, False{}, []}
          : Up.Pinned}
      {==}

# LAW: a tool left as it is, joined in front of the rest, is the one a lookup
# of its name finds
law left_first:
  for +t: M.Cli
  for r: Up.Tools
  for +m: String
  for e: {String.eq(M.tool.name(t), m) == True{} : Bool}
  {M.tool.find(M1.tools.of(Up.tools.join(Up.Pinned{t, False{}, []}, r)), m) == t : M.Cli}

def left_first(t, r, m, e):
  match r:
    case Up.Tools{+ts, _any, _sy, _asks, _bad}:
      %Equal.sym(Bool, String.eq(M.tool.name(t), m), True{}, e)
        : {M.tool.find.pick(_, t, M.tool.find(ts, m)) == t : M.Cli}
      {==}

# LAW: the first tool of a list, with whether it has the name decided
law hub_tool_step:
  for hit: Bool
  for +rs: List<&2, Up.Reply>
  for +only: String
  for +tn: String
  for +te: String
  for +tb: String
  for +s: M.Source
  for +t: List<&2, M.Cli>
  for +m: String
  for +nv: String
  for e: {String.eq(tn, m) == hit : Bool}
  for named: {String.is_empty(nv) == False{} : Bool}
  for hub: {M.tool.source(M.tool.find.pick(hit, M.Cli{tn, te, tb, s}, M.tool.find(t, m))) == M.Hub{nv} : M.Source}
  for ih: {M.tool.source(M.tool.find(t, m)) == M.Hub{nv} : M.Source}
    -> {M.tool.find(M1.tools.of(Up.tools.walk(rs, only, t)), m) == M.tool.find(t, m) : M.Cli}
  {M.tool.find(M1.tools.of(Up.tools.join(Up.tool.sel(U.chosen(only, tn), rs, M.Cli{tn, te, tb, s}),
    Up.tools.walk(rs, only, t))), m) == M.tool.find.pick(hit, M.Cli{tn, te, tb, s}, M.tool.find(t, m)) : M.Cli}

def hub_tool_step(hit, rs, only, tn, te, tb, s, t, m, nv, e, named, hub, ih):
  match hit:
    case True{}:
      %Equal.sym(M.Source, s, M.Hub{nv}, hub)
        : {M.tool.find(M1.tools.of(Up.tools.join(Up.tool.sel(U.chosen(only, tn), rs, M.Cli{tn, te, tb, _}),
          Up.tools.walk(rs, only, t))), m) == M.Cli{tn, te, tb, _} : M.Cli}
      %Equal.sym(Up.Pinned, Up.tool.sel(U.chosen(only, tn), rs, M.Cli{tn, te, tb, M.Hub{nv}}),
        Up.Pinned{M.Cli{tn, te, tb, M.Hub{nv}}, False{}, []},
        hub_tool_left(U.chosen(only, tn), rs, tn, te, tb, nv, named))
        : {M.tool.find(M1.tools.of(Up.tools.join(_, Up.tools.walk(rs, only, t))), m)
          == M.Cli{tn, te, tb, M.Hub{nv}} : M.Cli}
      left_first(M.Cli{tn, te, tb, M.Hub{nv}}, Up.tools.walk(rs, only, t), m, e)
    case False{}:
      +pin = Up.tool.sel(U.chosen(only, tn), rs, M.Cli{tn, te, tb, s})
      Equal.trans(M.Cli, M.tool.find(M1.tools.of(Up.tools.join(pin, Up.tools.walk(rs, only, t))), m),
        M.tool.find(M1.tools.of(Up.tools.walk(rs, only, t)), m), M.tool.find(t, m),
        Named.tjoin_skip(pin, Up.tools.walk(rs, only, t), tn, m,
          M2.sel_name(U.chosen(only, tn), rs, M.Cli{tn, te, tb, s}), e), ih(hub))

# LAW: the walk leaves the tool a name finds as it was, when a hub name pins it
law hub_tool_walk:
  for +rs: List<&2, Up.Reply>
  for +only: String
  for ts: List<&2, M.Cli>
  for +m: String
  for +nv: String
  for +named: {String.is_empty(nv) == False{} : Bool}
  for hub: {M.tool.source(M.tool.find(ts, m)) == M.Hub{nv} : M.Source}
  {M.tool.find(M1.tools.of(Up.tools.walk(rs, only, ts)), m) == M.tool.find(ts, m) : M.Cli}

def hub_tool_walk(rs, only, ts, m, nv, named, hub):
  match ts:
    case []:
      {==}
    case h <> +t:
      match h:
        case M.Cli{+tn, +te, +tb, +s}:
          hub_tool_step(String.eq(tn, m), rs, only, tn, te, tb, s, t, m, nv, {==}, named, hub,
            e => hub_tool_walk(rs, only, t, m, nv, named, e))

law hub_tool_read:
  for +only: String
  for r: M.Read
  for +rs: List<&2, Up.Reply>
  for +n: String
  for +nv: String
  for hub: {M.tool.source(M.tool.find(M.tools_of(r), n)) == M.Hub{nv} : M.Source}
  for named: {String.is_empty(nv) == False{} : Bool}
  {M.tool.find(M.tools_of(Up.next.model(Up.next(only, r, rs))), n) == M.tool.find(M.tools_of(r), n) : M.Cli}

def hub_tool_read(only, r, rs, n, nv, hub, named):
  match r:
    case M.Bad{_why}:
      {==}
    case M.Good{m}:
      match m:
        case M.Manifest{+pn, +pe, +pb, +hb, +hbpa, +hbpv, +ods, +ots}:
          M1.next_kept(M.Cli, x => M.tool.find(M.tools_of(x), n), only, rs, pn, pe, pb, hb, hbpa, hbpv, ods, ots,
            hub_tool_walk(rs, only, ots, n, nv, named, hub))

def Laws.upgrade_holds_hub_tool(w, up, n, nv, hub, named):
  match w:
    case W.World{args, +ledger, listing, replies, ups}:
      match args:
        case W.Args{on, +only, +here}:
          match on:
            case False{}:
              Eq.bit.absurd(&2,
                {M.tool.find(M.tools_of(P.ledger.next(W.World{W.Args{False{}, only, here}, ledger, listing, replies,
                  ups})), n)
                  == M.tool.find(M.tools_of(W.parsed(ledger)), n) : M.Cli}, up)
            case True{}:
              hub_tool_read(only, W.parsed(ledger), ups, n, nv, hub, named)
