# an upgrade that does not stop is `Up.done` over its two walks, so what holds
# of that holds of the upgrade
import Base
import ../../src/check/eq.bend as Eq
import ../../src/ledger/manifest.bend as M
import ../../src/ledger/upgrade.bend as U
import ../../src/lock/up.bend as Up
import ./LockPlannerFacts.bend as M1

# LAW: once the sources are asked for
law fin.srcs:
  for Q: Up.Next -> Type
  for srcs: Up.Srcs
  for +old: M.Manifest
  for +dd: Up.Deps
  for +tt: Up.Tools
  for +ig: String
  for qd: @fs:List<&2, Up.Found> -> {String.is_empty(Up.next.stop(Up.done(old, dd, tt, ig, fs))) == True{} : Bool} ->
    Q(Up.done(old, dd, tt, ig, fs))
  for se: {String.is_empty(Up.next.stop(Up.got.srcs(srcs, old, dd, tt, ig))) == True{} : Bool}
  Q(Up.got.srcs(srcs, old, dd, tt, ig))

def fin.srcs(Q, srcs, old, dd, tt, ig, qd, se):
  match srcs:
    case Up.Srcs{fs}:
      qd(fs)(se)
    case Up.SrcsWait{ask}:
      Eq.bit.absurd(&1, Q(Up.got.srcs(Up.SrcsWait{ask}, old, dd, tt, ig)), se)
    case Up.SrcsNo{+why}:
      Eq.bit.absurd(&1, Q(Up.got.srcs(Up.SrcsNo{why}, old, dd, tt, ig)), M1.mv.halt_clash(why, se))

# LAW: once `.gitignore` is asked for
law fin.ignore:
  for Q: Up.Next -> Type
  for said: Up.Said
  for +srcs: Up.Srcs
  for +old: M.Manifest
  for +dd: Up.Deps
  for +tt: Up.Tools
  for qd: @+ig:String -> @fs:List<&2, Up.Found> ->
    {String.is_empty(Up.next.stop(Up.done(old, dd, tt, ig, fs))) == True{} : Bool} -> Q(Up.done(old, dd, tt, ig, fs))
  for se: {String.is_empty(Up.next.stop(Up.got.ignore(said, srcs, old, dd, tt))) == True{} : Bool}
  Q(Up.got.ignore(said, srcs, old, dd, tt))

def fin.ignore(Q, said, srcs, old, dd, tt, qd, se):
  match said:
    case Up.Said{+ig}:
      fin.srcs(Q, srcs, old, dd, tt, ig, qd(ig), se)
    case Up.Unsaid{+why}:
      Eq.bit.absurd(&1, Q(Up.got.ignore(Up.Unsaid{why}, srcs, old, dd, tt)), M1.mv.halt_clash(why, se))
    case Up.Unasked{ask}:
      Eq.bit.absurd(&1, Q(Up.got.ignore(Up.Unasked{ask}, srcs, old, dd, tt)), se)

# the questions a dependency walk leaves open
def asks.of(dd: Up.Deps) -> List<&2, Up.Ask>:
  Up.Deps{_ds, _ss, _es, _m, _sy, _tr, asks, _bad} = dd
  asks

# why a dependency walk refuses, "" when it does not
def bad.of(dd: Up.Deps) -> String:
  Up.Deps{_ds, _ss, _es, _m, _sy, _tr, _asks, bad} = dd
  bad

# the questions a tool walk leaves open
def tool.asks(tt: Up.Tools) -> List<&2, Up.Ask>:
  Up.Tools{_ts, _m, _sy, asks, _bad} = tt
  asks

# why a tool walk refuses, "" when it does not
def tool.bad(tt: Up.Tools) -> String:
  Up.Tools{_ts, _m, _sy, _asks, bad} = tt
  bad

# LAW: once both walks are done
law fin.pins:
  for Q: Up.Next -> Type
  for dd: Up.Deps
  for tt: Up.Tools
  for +rs: List<&2, Up.Reply>
  for +old: M.Manifest
  for qd: {asks.of(dd) == [] : List<&2, Up.Ask>} -> {String.is_empty(bad.of(dd)) == True{} : Bool} ->
    {tool.asks(tt) == [] : List<&2, Up.Ask>} -> {String.is_empty(tool.bad(tt)) == True{} : Bool} -> @+ig:String ->
    @fs:List<&2, Up.Found> -> {String.is_empty(Up.next.stop(Up.done(old, dd, tt, ig, fs))) == True{} : Bool} ->
    Q(Up.done(old, dd, tt, ig, fs))
  for se: {String.is_empty(Up.next.stop(Up.pins(dd, tt, rs, old))) == True{} : Bool}
  Q(Up.pins(dd, tt, rs, old))

def fin.pins(Q, dd, tt, rs, old, qd, se):
  match dd tt:
    case Up.Deps{+ds, +ss, +es, +dm, +dsy, +dtr, +da, SCon{+c, +cs}} Up.Tools{+ts, +tm, +tsy, +ta, +tb}:
      Eq.bit.absurd(&1, Q(Up.pins(Up.Deps{ds, ss, es, dm, dsy, dtr, da, SCon{c, cs}}, Up.Tools{ts, tm, tsy, ta, tb}, rs,
        old)), se)
    case Up.Deps{+ds, +ss, +es, +dm, +dsy, +dtr, +da, SNil{}} Up.Tools{+ts, +tm, +tsy, +ta, SCon{+c, +cs}}:
      Eq.bit.absurd(&1, Q(Up.pins(Up.Deps{ds, ss, es, dm, dsy, dtr, da, ""}, Up.Tools{ts, tm, tsy, ta, SCon{c, cs}}, rs,
        old)), se)
    case Up.Deps{+ds, +ss, +es, +dm, +dsy, +dtr, +a <> +as, SNil{}} Up.Tools{+ts, +tm, +tsy, +ta, SNil{}}:
      Eq.bit.absurd(&1, Q(Up.pins(Up.Deps{ds, ss, es, dm, dsy, dtr, a <> as, ""}, Up.Tools{ts, tm, tsy, ta, ""}, rs,
        old)), se)
    case Up.Deps{+ds, +ss, +es, +dm, +dsy, +dtr, [], SNil{}} Up.Tools{+ts, +tm, +tsy, +a <> +as, SNil{}}:
      Eq.bit.absurd(&1, Q(Up.pins(Up.Deps{ds, ss, es, dm, dsy, dtr, [], ""}, Up.Tools{ts, tm, tsy, a <> as, ""}, rs,
        old)), se)
    case Up.Deps{+ds, +ss, +es, +dm, +dsy, +dtr, [], SNil{}} Up.Tools{+ts, +tm, +tsy, [], SNil{}}:
      fin.ignore(Q, Up.text.said(rs, Up.Ignore{}), Up.ask.srcs(List.is_empty(&2, U.Swap, es), rs), old,
        Up.Deps{ds, ss, es, dm, dsy, dtr, [], ""}, Up.Tools{ts, tm, tsy, [], ""}, qd({==})({==})({==})({==}), se)

# LAW: once `--package` is known to name something
law fin.known:
  for Q: Up.Next -> Type
  for k: Bool
  for +only: String
  for +rs: List<&2, Up.Reply>
  for +name: String
  for +entry: String
  for +bin: String
  for +hub: String
  for +pa: String
  for +pv: String
  for +ds: List<&2, M.Dep>
  for +ts: List<&2, M.Cli>
  for qd: {asks.of(Up.deps.walk(rs, only, M.hub.or(hub), ds)) == [] : List<&2, Up.Ask>} ->
    {String.is_empty(bad.of(Up.deps.walk(rs, only, M.hub.or(hub), ds))) == True{} : Bool} ->
    {tool.asks(Up.tools.walk(rs, only, M.hub.or(hub), ts)) == [] : List<&2, Up.Ask>} ->
    {String.is_empty(tool.bad(Up.tools.walk(rs, only, M.hub.or(hub), ts))) == True{} : Bool} -> @+ig:String ->
    @fs:List<&2, Up.Found> -> {String.is_empty(Up.next.stop(Up.done(M.Manifest{name, entry, bin, hub, pa, pv, ds, ts},
      Up.deps.walk(rs, only, M.hub.or(hub), ds), Up.tools.walk(rs, only, M.hub.or(hub),
        ts), ig, fs))) == True{} : Bool} ->
    Q(Up.done(M.Manifest{name, entry, bin, hub, pa, pv, ds, ts}, Up.deps.walk(rs, only, M.hub.or(hub), ds),
      Up.tools.walk(rs, only, M.hub.or(hub), ts), ig, fs))
  for se: {String.is_empty(Up.next.stop(Up.known(k, only, rs, M.Manifest{name, entry, bin, hub, pa, pv, ds, ts})))
    == True{} : Bool}
  Q(Up.known(k, only, rs, M.Manifest{name, entry, bin, hub, pa, pv, ds, ts}))

def fin.known(Q, k, only, rs, name, entry, bin, hub, pa, pv, ds, ts, qd, se):
  match k:
    case False{}:
      Eq.bit.absurd(&1, Q(Up.known(False{}, only, rs, M.Manifest{name, entry, bin, hub, pa, pv, ds, ts})), se)
    case True{}:
      fin.pins(Q, Up.deps.walk(rs, only, M.hub.or(hub), ds), Up.tools.walk(rs, only, M.hub.or(hub), ts), rs,
        M.Manifest{name, entry, bin, hub, pa, pv, ds, ts}, qd, se)
