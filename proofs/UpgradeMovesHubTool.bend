# proofs of laws/UpgradeMovesHubTool.bend
import Base
import ../src/check/eq.bend as Eq
import ../src/check/str.bend as Str
import ../src/ez/named.bend as Named
import ../src/hub/newest.bend as New
import ../src/ledger/manifest.bend as M
import ../src/ledger/upgrade.bend as U
import ../src/lock/plan.bend as P
import ../src/lock/world.bend as W
import ../src/lock/up.bend as Up
import ../laws/UpgradeMovesHubTool.bend as Laws
import ../laws/defs/HubFollowed.bend as D3
import ../laws/defs/LockInputs.bend as D1
import ./UpgradeOnlyNamedPackage.bend as Only
import ./lemmas/HubNewest.bend as M6
import ./lemmas/LockPlannerFacts.bend as M2
import ./lemmas/PlanEffectFacts.bend as M3
import ./lemmas/UpgradeFinished.bend as M4
import ./lemmas/UpgradeKeepsNames.bend as M1

# ---------------------------------------------------------------------------
# What holds of the pin one tool comes to holds of the tool the ledger names
# after an upgrade that does not stop: that it is the tool `goal`.

# what a pin that neither waits nor refuses keeps
def pin.at(+goal: M.Cli, p: Up.Pinned) -> Type:
  match p:
    case Up.Pinned{t, _moved, _says}:
      {t == goal : M.Cli}
    case Up.PinWait{asks}:
      {List.is_empty(&2, Up.Ask, asks) == False{} : Bool}
    case Up.PinHalt{_why}:
      Unit

# and what a walk does, of the tool named `n`
def walk.at(+goal: M.Cli, tt: Up.Tools, +n: String) -> Type:
  Up.Tools{ts, _m, _sy, asks, bad} = tt
  {asks == [] : List<&2, Up.Ask>} -> {String.is_empty(bad) == True{} : Bool} -> {M.tool.find(ts, n) == goal : M.Cli}

# LAW: a walk that waits is not done
law wait_open:
  for A: Type
  for +q: Up.Ask
  for +qs: List<&2, Up.Ask>
  for +asks: List<&2, Up.Ask>
  for ea: {List.append(&2, Up.Ask, q <> qs, asks) == [] : List<&2, Up.Ask>}
  A

def wait_open(A, q, qs, asks, ea):
  Eq.bit.absurd(&1, A, Equal.cong(List<&2, Up.Ask>, Bool, xs => List.is_empty(&2, Up.Ask, xs),
    q <> List.append(&2, Up.Ask, qs, asks), [], ea))

# LAW: the tool a list starts with, when it has the name
law found_first:
  for +goal: M.Cli
  for +t: M.Cli
  for +ts: List<&2, M.Cli>
  for +x: String
  for +n: String
  for nf: {M.tool.name(t) == x : String}
  for e: {String.eq(x, n) == True{} : Bool}
  for h: {t == goal : M.Cli}
  {M.tool.find(t <> ts, n) == goal : M.Cli}

def found_first(goal, t, ts, x, n, nf, e, h):
  %Equal.sym(Bool, String.eq(M.tool.name(t), n), True{},
    Equal.trans(Bool, String.eq(M.tool.name(t), n), String.eq(x, n), True{},
      Equal.cong(String, Bool, y => String.eq(y, n), M.tool.name(t), x, nf), e))
    : {M.tool.find.pick(_, t, M.tool.find(ts, n)) == goal : M.Cli}
  h

# LAW: and one further on, when it does not
law found_later:
  for +goal: M.Cli
  for +t: M.Cli
  for +ts: List<&2, M.Cli>
  for +x: String
  for +n: String
  for nf: {M.tool.name(t) == x : String}
  for e: {String.eq(x, n) == False{} : Bool}
  for h: {M.tool.find(ts, n) == goal : M.Cli}
  {M.tool.find(t <> ts, n) == goal : M.Cli}

def found_later(goal, t, ts, x, n, nf, e, h):
  %Equal.sym(Bool, String.eq(M.tool.name(t), n), False{},
    Equal.trans(Bool, String.eq(M.tool.name(t), n), String.eq(x, n), False{},
      Equal.cong(String, Bool, y => String.eq(y, n), M.tool.name(t), x, nf), e))
    : {M.tool.find.pick(_, t, M.tool.find(ts, n)) == goal : M.Cli}
  h

# LAW: the pin of the tool looked for, in front of the rest
law at_hit:
  for +goal: M.Cli
  for p: Up.Pinned
  for r: Up.Tools
  for +x: String
  for +n: String
  for nf: {M2.pinned.name(p, x) == x : String}
  for e: {String.eq(x, n) == True{} : Bool}
  for h: pin.at(goal, p)
  walk.at(goal, Up.tools.join(p, r), n)

def at_hit(goal, p, r, x, n, nf, e, h):
  match p r:
    case Up.Pinned{+t, _m, _says} Up.Tools{+ts, _any, _sy, _asks, _bad}:
      _ea => _eb => found_first(goal, t, ts, x, n, nf, e, h)
    case Up.PinWait{[]} Up.Tools{+ts, _any, _sy, _asks, _bad}:
      _ea => _eb => Eq.bit.absurd2(&1, {M.tool.find(ts, n) == goal : M.Cli}, h)
    case Up.PinWait{+q <> +qs} Up.Tools{+ts, _any, _sy, +asks, _bad}:
      ea => _eb => wait_open({M.tool.find(ts, n) == goal : M.Cli}, q, qs, asks, ea)
    case Up.PinHalt{+why} Up.Tools{+ts, _any, _sy, _asks, _bad}:
      _ea => eb => Eq.bit.absurd(&1, {M.tool.find(ts, n) == goal : M.Cli}, M2.mv.halt_clash(why, eb))

# LAW: the pin of another tool, in front of the rest
law at_miss:
  for +goal: M.Cli
  for p: Up.Pinned
  for r: Up.Tools
  for +x: String
  for +n: String
  for nf: {M2.pinned.name(p, x) == x : String}
  for e: {String.eq(x, n) == False{} : Bool}
  for ih: walk.at(goal, r, n)
  walk.at(goal, Up.tools.join(p, r), n)

def at_miss(goal, p, r, x, n, nf, e, ih):
  match p r:
    case Up.Pinned{+t, _m, _says} Up.Tools{+ts, _any, _sy, _asks, _bad}:
      ea => eb => found_later(goal, t, ts, x, n, nf, e, ih(ea)(eb))
    case Up.PinWait{[]} Up.Tools{+ts, _any, _sy, _asks, _bad}:
      ih
    case Up.PinWait{+q <> +qs} Up.Tools{+ts, _any, _sy, +asks, _bad}:
      ea => _eb => wait_open({M.tool.find(ts, n) == goal : M.Cli}, q, qs, asks, ea)
    case Up.PinHalt{+why} Up.Tools{+ts, _any, _sy, _asks, _bad}:
      _ea => eb => Eq.bit.absurd(&1, {M.tool.find(ts, n) == goal : M.Cli}, M2.mv.halt_clash(why, eb))

# LAW: one tool of the walk
law at_step:
  for +goal: M.Cli
  for hit: Bool
  for +rs: List<&2, Up.Reply>
  for +only: String
  for +hub: String
  for +t: M.Cli
  for +ts: List<&2, M.Cli>
  for +n: String
  for e: {String.eq(M.tool.name(t), n) == hit : Bool}
  for ne: {String.is_empty(M.source.nv(M.tool.source(M.tool.find.pick(hit, t, M.tool.find(ts, n))))) == False{} : Bool}
  for h: pin.at(goal, Up.tool.sel(U.chosen(only, M.tool.name(M.tool.find.pick(hit, t, M.tool.find(ts, n)))), rs, only,
    hub, M.tool.find.pick(hit, t, M.tool.find(ts, n))))
  for ih: {String.is_empty(M.source.nv(M.tool.source(M.tool.find(ts, n)))) == False{} : Bool} ->
    pin.at(goal, Up.tool.sel(U.chosen(only, M.tool.name(M.tool.find(ts, n))), rs, only, hub,
      M.tool.find(ts, n))) -> walk.at(goal, Up.tools.walk(rs, only, hub, ts), n)
  walk.at(goal, Up.tools.join(Up.tool.sel(U.chosen(only, M.tool.name(t)), rs, only, hub, t),
    Up.tools.walk(rs, only, hub, ts)), n)

def at_step(goal, hit, rs, only, hub, t, ts, n, e, ne, h, ih):
  match hit:
    case True{}:
      at_hit(goal, Up.tool.sel(U.chosen(only, M.tool.name(t)), rs, only, hub, t), Up.tools.walk(rs, only, hub, ts),
        M.tool.name(t), n,
        M2.sel_name(U.chosen(only, M.tool.name(t)), rs, only, hub, t), e, h)
    case False{}:
      at_miss(goal, Up.tool.sel(U.chosen(only, M.tool.name(t)), rs, only, hub, t), Up.tools.walk(rs, only, hub, ts),
        M.tool.name(t), n,
        M2.sel_name(U.chosen(only, M.tool.name(t)), rs, only, hub, t), e, ih(ne)(h))

# LAW: the walk keeps what the pin of the tool a name finds does
law at_walk:
  for +goal: M.Cli
  for +rs: List<&2, Up.Reply>
  for +only: String
  for +hub: String
  for ts: List<&2, M.Cli>
  for +n: String
  for ne: {String.is_empty(M.source.nv(M.tool.source(M.tool.find(ts, n)))) == False{} : Bool}
  for h: pin.at(goal, Up.tool.sel(U.chosen(only, M.tool.name(M.tool.find(ts, n))), rs, only, hub, M.tool.find(ts, n)))
  walk.at(goal, Up.tools.walk(rs, only, hub, ts), n)

def at_walk(goal, rs, only, hub, ts, n, ne, h):
  match ts:
    case []:
      Eq.bit.absurd2(&1, walk.at(goal, Up.tools.walk(rs, only, hub, []), n), ne)
    case +t <> +tl:
      at_step(goal, String.eq(M.tool.name(t), n), rs, only, hub, t, tl, n, {==}, ne, h,
        a => b => at_walk(goal, rs, only, hub, tl, n, a, b))

# LAW: a finished upgrade has the walk's tools, or the ones it had when
# nothing moved
law at_done:
  for +goal: M.Cli
  for +name: String
  for +entry: String
  for +bin: String
  for +hub: String
  for +pa: String
  for +pv: String
  for +ods: List<&2, M.Dep>
  for +ots: List<&2, M.Cli>
  for dd: Up.Deps
  for tt: Up.Tools
  for +ig: String
  for fs: List<&2, Up.Found>
  for +n: String
  for st: {M2.tstay(tt, ots) == ots : List<&2, M.Cli>}
  for ta: {M4.tool.asks(tt) == [] : List<&2, Up.Ask>}
  for tb: {String.is_empty(M4.tool.bad(tt)) == True{} : Bool}
  for h: walk.at(goal, tt, n)
  {M.tool.find(M.tools_of(Up.next.model(Up.done(M.Manifest{name, entry, bin, hub, pa, pv, ods, ots}, dd, tt, ig,
    fs))), n) == goal : M.Cli}

def at_done(goal, _name, _entry, _bin, _hub, _pa, _pv, _ods, ots, dd, tt, _ig, _fs, n, st, ta, tb, h):
  match dd tt:
    case Up.Deps{_ds, _ss, _es, True{}, _dsy, _dtr, _da, _db} Up.Tools{+ts, _tm, _tsy, _asks, _bad}:
      h(ta)(tb)
    case Up.Deps{_ds, _ss, _es, False{}, _dsy, _dtr, _da, _db} Up.Tools{+ts, True{}, _tsy, _asks, _bad}:
      h(ta)(tb)
    case Up.Deps{_ds, _ss, _es, False{}, _dsy, _dtr, _da, _db} Up.Tools{+ts, False{}, _tsy, [], SNil{}}:
      %st : {M.tool.find(_, n) == goal : M.Cli}
      h({==})({==})
    case Up.Deps{_ds, _ss, _es, False{}, _dsy, _dtr, _da, _db} Up.Tools{+ts, False{}, _tsy, [], SCon{_c, _cs}}:
      Eq.bit.absurd(&1, {M.tool.find(ots, n) == goal : M.Cli}, tb)
    case Up.Deps{_ds, _ss, _es, False{}, _dsy, _dtr, _da, _db} Up.Tools{+ts, False{}, _tsy, +q <> +qs, _bad}:
      Eq.bit.absurd(&1, {M.tool.find(ots, n) == goal : M.Cli}, Equal.cong(List<&2, Up.Ask>, Bool,
        xs => List.is_empty(&2, Up.Ask, xs),
        q <> qs, [], ta))

# LAW: and so has the ledger the upgrade leaves, when it does not stop
law at_read:
  for +goal: M.Cli
  for r: M.Read
  for +only: String
  for +rs: List<&2, Up.Reply>
  for +n: String
  for +ne: {String.is_empty(M.source.nv(M.tool.source(Laws.tool.of(r, n)))) == False{} : Bool}
  for h: pin.at(goal, Up.tool.sel(U.chosen(only, M.tool.name(Laws.tool.of(r, n))), rs, only, M.hub_of(r),
    Laws.tool.of(r, n)))
  for se: {String.is_empty(Up.next.stop(Up.next(only, r, rs))) == True{} : Bool}
  {Laws.tool.of(Up.next.model(Up.next(only, r, rs)), n) == goal : M.Cli}

def at_read(goal, r, only, rs, n, ne, h, se):
  match r:
    case M.Bad{+why}:
      Eq.bit.absurd2(&1, {Laws.tool.of(Up.next.model(Up.next(only, M.Bad{why}, rs)), n) == goal : M.Cli}, ne)
    case M.Good{m}:
      match m:
        case M.Manifest{+name, +entry, +bin, +hub, +pa, +pv, +ds, +ts}:
          M4.fin.known(nx => {Laws.tool.of(Up.next.model(nx), n) == goal : M.Cli},
            Bool.or(U.known(only, ds), M.tool.known(only, ts)),
            only, rs, name, entry, bin, hub, pa, pv, ds, ts,
            _ea => _eb => ta => tb => ig => fs => _se => at_done(goal, name, entry, bin, hub, pa, pv, ds, ts,
              Up.deps.walk(rs, only, M.hub.or(hub), ds), Up.tools.walk(rs, only, M.hub.or(hub), ts), ig, fs, n,
              M2.tq.all(rs, only, M.hub.or(hub), ts), ta, tb, at_walk(goal, rs, only, M.hub.or(hub), ts, n, ne, h)), se)

# ---------------------------------------------------------------------------
# the tool a name finds

# LAW: a source at a hub version names one
law hub_full:
  for src: M.Source
  for e: {String.is_empty(D1.hub.version(src)) == False{} : Bool}
  {String.is_empty(M.source.nv(src)) == False{} : Bool}

def hub_full(src, e):
  match src:
    case M.Hub{_nv}:
      e
    case M.Git{_url, _rev, _tag, _root, _nar, _vend}:
      Eq.bit.absurd2(&2, {True{} == False{} : Bool}, e)
    case M.Member{_path, +nv}:
      Eq.bit.absurd2(&2, {String.is_empty(nv) == False{} : Bool}, e)

# LAW: the tool a scan answers has the name asked for, when it names a version
law named_pick:
  for hit: Bool
  for +t: M.Cli
  for +ts: List<&2, M.Cli>
  for +n: String
  for e: {String.eq(M.tool.name(t), n) == hit : Bool}
  for ne: {String.is_empty(M.source.nv(M.tool.source(M.tool.find.pick(hit, t, M.tool.find(ts, n))))) == False{} : Bool}
  for ih: {String.is_empty(M.source.nv(M.tool.source(M.tool.find(ts, n)))) == False{} : Bool} ->
    {M.tool.name(M.tool.find(ts, n)) == n : String}
  {M.tool.name(M.tool.find.pick(hit, t, M.tool.find(ts, n))) == n : String}

def named_pick(hit, t, _ts, n, e, ne, ih):
  match hit:
    case True{}:
      Str.string_eq_true(M.tool.name(t), n, e)
    case False{}:
      ih(ne)

# LAW: over a list of tools
law named_find:
  for ts: List<&2, M.Cli>
  for +n: String
  for ne: {String.is_empty(M.source.nv(M.tool.source(M.tool.find(ts, n)))) == False{} : Bool}
  {M.tool.name(M.tool.find(ts, n)) == n : String}

def named_find(ts, n, ne):
  match ts:
    case []:
      Eq.bit.absurd2(&2, {"" == n : String}, ne)
    case +t <> +tl:
      named_pick(String.eq(M.tool.name(t), n), t, tl, n, {==}, ne, a => named_find(tl, n, a))

# LAW: and over a ledger
law named_of:
  for r: M.Read
  for +n: String
  for ne: {String.is_empty(M.source.nv(M.tool.source(Laws.tool.of(r, n)))) == False{} : Bool}
  {M.tool.name(Laws.tool.of(r, n)) == n : String}

def named_of(r, n, ne):
  named_find(M.tools_of(r), n, ne)

# LAW: so what an upgrade follows by the name asked for, it follows by the
# tool's own
law followed_own:
  for +r: M.Read
  for +only: String
  for +n: String
  for +fo: {D3.followed(only, n, M.tool.source(Laws.tool.of(r, n))) == True{} : Bool}
  {D3.followed(only, M.tool.name(Laws.tool.of(r, n)), M.tool.source(Laws.tool.of(r, n))) == True{} : Bool}

def followed_own(r, only, n, fo):
  +t : M.Cli = Laws.tool.of(r, n)
  Equal.trans(Bool, D3.followed(only, M.tool.name(t), M.tool.source(t)), D3.followed(only, n, M.tool.source(t)), True{},
    Equal.cong(String, Bool, x => D3.followed(only, x, M.tool.source(t)), M.tool.name(t), n,
      named_of(r, n, hub_full(M.tool.source(t), M6.fo_full(only, n, M.tool.source(t), fo)))), fo)

# ---------------------------------------------------------------------------
# what a tool the upgrade follows comes to

# LAW: what the search for a newer version says
law tool_newer:
  for +rs: List<&2, Up.Reply>
  for +only: String
  for +hub: String
  for t: M.Cli
  for +fo: {D3.followed(only, M.tool.name(t), M.tool.source(t)) == True{} : Bool}
  {Up.tool.sel(U.chosen(only, M.tool.name(t)), rs, only, hub, t)
    == Up.tool.as(Up.dep.newer(Up.newer(rs, hub, D1.hub.version(M.tool.source(t))),
      M.Dep{M.tool.name(t), "", "", M.tool.source(t)}, D1.hub.version(M.tool.source(t))), t) : Up.Pinned}

def tool_newer(rs, only, hub, t, fo):
  match t:
    case M.Cli{+tn, +te, +tb, src}:
      match src:
        case M.Hub{+was}:
          +c : M.Cli = M.Cli{tn, te, tb, M.Hub{was}}
          +d : M.Dep = M.Dep{tn, "", "", M.Hub{was}}
          Equal.trans(Up.Pinned, Up.tool.sel(U.chosen(only, tn), rs, only, hub, c),
            Up.tool.as(Up.dep.one(U.aim(U.chosen(only, tn), M.Hub{was}), rs, only, hub, d), c),
            Up.tool.as(Up.dep.newer(Up.newer(rs, hub, was), d, was), c),
            M2.t.as(rs, only, hub, tn, te, tb, was, M6.fo_chosen(only, tn, M.Hub{was}, fo),
              M6.fo_full(only, tn, M.Hub{was}, fo)),
            Equal.cong(Up.Fate, Up.Pinned, x => Up.tool.as(x, c),
              Up.dep.one(U.aim(U.chosen(only, tn), M.Hub{was}), rs, only, hub, d),
              Up.dep.newer(Up.newer(rs, hub, was), d, was),
              M2.one_newer(rs, only, hub, tn, "", "", was, M6.fo_chosen(only, tn, M.Hub{was}, fo),
                M6.fo_named(only, tn, M.Hub{was}, fo), M6.fo_full(only, tn, M.Hub{was}, fo))))
        case M.Git{+url, +rev, +tag, +root, +nar, +vend}:
          +s : M.Source = M.Git{url, rev, tag, root, nar, vend}
          Eq.bit.absurd2(&2, {Up.tool.sel(U.chosen(only, tn), rs, only, hub, M.Cli{tn, te, tb, s})
            == Up.tool.as(Up.dep.newer(Up.newer(rs, hub, ""), M.Dep{tn, "", "", s}, ""), M.Cli{tn, te, tb, s})
              : Up.Pinned}, M6.fo_full(only, tn, s, fo))
        case M.Member{+path, +mn}:
          +s : M.Source = M.Member{path, mn}
          Eq.bit.absurd2(&2, {Up.tool.sel(U.chosen(only, tn), rs, only, hub, M.Cli{tn, te, tb, s})
            == Up.tool.as(Up.dep.newer(Up.newer(rs, hub, ""), M.Dep{tn, "", "", s}, ""), M.Cli{tn, te, tb, s})
              : Up.Pinned}, M6.fo_full(only, tn, s, fo))

# LAW: the pin a search that found another version makes
law newer_pin:
  for got: Up.Newer
  for +tn: String
  for +te: String
  for +tb: String
  for +was: String
  for +nv: String
  for +hash: String
  for t: M2.nt.at(got, nv, hash)
  pin.at(M.Cli{tn, te, tb, M.Hub{nv}},
    Up.tool.as(Up.dep.newer(got, M.Dep{tn, "", "", M.Hub{was}}, was), M.Cli{tn, te, tb, M.Hub{was}}))

def newer_pin(got, tn, te, tb, was, nv, _hash, t):
  match got:
    case Up.Newest{}:
      Empty.absurd(pin.at(M.Cli{tn, te, tb, M.Hub{nv}},
        Up.tool.as(Up.dep.newer(Up.Newest{}, M.Dep{tn, "", "", M.Hub{was}}, was), M.Cli{tn, te, tb, M.Hub{was}})), t)
    case Up.Newer{+v, _h, _entry}:
      (ev, _eh) = t
      Equal.cong(String, M.Cli, x => M.Cli{tn, te, tb, M.Hub{x}}, v, nv, ev)
    case Up.NewAsk{_ask}:
      {==}
    case Up.NewNo{_why}:
      Unit{}

# LAW: or one that found the version it is at
law newest_pin:
  for same: Bool
  for +rs: List<&2, Up.Reply>
  for +hub: String
  for +tn: String
  for +te: String
  for +tb: String
  for +was: String
  for +nv: String
  for +hash: String
  for es: {String.eq(nv, was) == same : Bool}
  pin.at(M.Cli{tn, te, tb, M.Hub{nv}},
    Up.tool.as(Up.dep.newer(Up.newer.other(same, rs, hub, Named.hub.part(was), nv, hash),
      M.Dep{tn, "", "", M.Hub{was}}, was), M.Cli{tn, te, tb, M.Hub{was}}))

def newest_pin(same, rs, hub, tn, te, tb, was, nv, hash, es):
  match same:
    case True{}:
      Equal.cong(String, M.Cli, x => M.Cli{tn, te, tb, M.Hub{x}}, was, nv,
        Equal.sym(String, nv, was, Str.string_eq_true(nv, was, es)))
    case False{}:
      newer_pin(Up.newer.named(Up.newer.ok(Named.hub.part(was), nv, hash), rs, hub, Named.hub.part(was), nv, hash), tn,
        te, tb, was, nv, hash,
        M2.nt.named(Up.newer.ok(Named.hub.part(was), nv, hash), rs, hub, Named.hub.part(was), nv, hash))

# LAW: so a tool the upgrade follows comes to the version the hub names newest
law followed_pin:
  for +rs: List<&2, Up.Reply>
  for +only: String
  for +hub: String
  for t: M.Cli
  for +n: String
  for +text: String
  for +nv: String
  for +hash: String
  for +fo: {D3.followed(only, M.tool.name(t), M.tool.source(t)) == True{} : Bool}
  for en: {M.tool.name(t) == n : String}
  for said: {Up.text.said(rs, Up.HubName{hub, Named.hub.part(D1.hub.version(M.tool.source(t)))}) == Up.Said{text}
    : Up.Said}
  for newest: {New.latest(text) == New.Latest{nv, hash} : New.Latest}
  pin.at(M.Cli{n, M.tool.entry(t), M.tool.bin(t), M.Hub{nv}},
    Up.tool.sel(U.chosen(only, M.tool.name(t)), rs, only, hub, t))

def followed_pin(rs, only, hub, t, n, text, nv, hash, fo, en, said, newest):
  match t:
    case M.Cli{+tn, +te, +tb, src}:
      match src:
        case M.Hub{+was}:
          +c : M.Cli = M.Cli{tn, te, tb, M.Hub{was}}
          +d : M.Dep = M.Dep{tn, "", "", M.Hub{was}}
          %en : pin.at(M.Cli{_, te, tb, M.Hub{nv}}, Up.tool.sel(U.chosen(only, tn), rs, only, hub, c))
          %Equal.sym(Up.Pinned, Up.tool.sel(U.chosen(only, tn), rs, only, hub, c),
            Up.tool.as(Up.dep.newer(Up.newer(rs, hub, was), d, was), c), tool_newer(rs, only, hub, c, fo))
            : pin.at(M.Cli{tn, te, tb, M.Hub{nv}}, _)
          %Equal.sym(Up.Newer, Up.newer(rs, hub, was),
            Up.newer.other(String.eq(nv, was), rs, hub, Named.hub.part(was), nv, hash),
            M6.newer_said(rs, hub, was, text, nv, hash, said, newest))
            : pin.at(M.Cli{tn, te, tb, M.Hub{nv}}, Up.tool.as(Up.dep.newer(_, d, was), c))
          newest_pin(String.eq(nv, was), rs, hub, tn, te, tb, was, nv, hash, {==})
        case M.Git{+url, +rev, +tag, +root, +nar, +vend}:
          +s : M.Source = M.Git{url, rev, tag, root, nar, vend}
          Eq.bit.absurd2(&1, pin.at(M.Cli{n, te, tb, M.Hub{nv}},
            Up.tool.sel(U.chosen(only, tn), rs, only, hub, M.Cli{tn, te, tb, s})), M6.fo_full(only, tn, s, fo))
        case M.Member{+path, +mn}:
          +s : M.Source = M.Member{path, mn}
          Eq.bit.absurd2(&1, pin.at(M.Cli{n, te, tb, M.Hub{nv}},
            Up.tool.sel(U.chosen(only, tn), rs, only, hub, M.Cli{tn, te, tb, s})), M6.fo_full(only, tn, s, fo))

def Laws.upgrade_tool_newest(w, n, text, nv, hash, up, fo, said, newest, ok):
  match w:
    case W.World{args, +ledger, +listing, +replies, +ups}:
      match args:
        case W.Args{u, +only, +here}:
          match u:
            case False{}:
              +w0 : W.World = W.World{W.Args{False{}, only, here}, ledger, listing, replies, ups}
              Eq.bit.absurd(&2, {Laws.tool.of(P.ledger.next(w0), n) == M.Cli{n, M.tool.entry(Laws.tool.was(w0, n)),
                M.tool.bin(Laws.tool.was(w0, n)), M.Hub{nv}} : M.Cli}, up)
            case True{}:
              +r : M.Read = W.parsed(ledger)
              +t : M.Cli = Laws.tool.of(r, n)
              +full = hub_full(M.tool.source(t), M6.fo_full(only, n, M.tool.source(t), fo))
              at_read(M.Cli{n, M.tool.entry(t), M.tool.bin(t), M.Hub{nv}}, r, only, ups, n, full,
                followed_pin(ups, only, M.hub_of(r), t, n, text, nv, hash, followed_own(r, only, n, fo),
                  named_of(r, n, full), said, newest),
                M3.mv.stop_empty(Up.next(only, r, ups), listing, replies, ok))

# ---------------------------------------------------------------------------
# A search that fails stops the upgrade: one that went on would leave any tool
# at all under that name.

# LAW: the pin a failed search makes holds of any tool
law failed_pin:
  for +goal: M.Cli
  for +rs: List<&2, Up.Reply>
  for +only: String
  for +hub: String
  for +t: M.Cli
  for +why: String
  for +fo: {D3.followed(only, M.tool.name(t), M.tool.source(t)) == True{} : Bool}
  for no: {Up.newer(rs, hub, D1.hub.version(M.tool.source(t))) == Up.NewNo{why} : Up.Newer}
  pin.at(goal, Up.tool.sel(U.chosen(only, M.tool.name(t)), rs, only, hub, t))

def failed_pin(goal, rs, only, hub, t, why, fo, no):
  +was = D1.hub.version(M.tool.source(t))
  +d : M.Dep = M.Dep{M.tool.name(t), "", "", M.tool.source(t)}
  %Equal.sym(Up.Pinned, Up.tool.sel(U.chosen(only, M.tool.name(t)), rs, only, hub, t),
    Up.tool.as(Up.dep.newer(Up.newer(rs, hub, was), d, was), t), tool_newer(rs, only, hub, t, fo)) : pin.at(goal, _)
  %Equal.sym(Up.Newer, Up.newer(rs, hub, was), Up.NewNo{why}, no)
    : pin.at(goal, Up.tool.as(Up.dep.newer(_, d, was), t))
  Unit{}

# LAW: with whether the lock refuses decided
law failed_stops:
  for b: Bool
  for +r: M.Read
  for +only: String
  for +rs: List<&2, Up.Reply>
  for +listing: W.Listing
  for +replies: List<&2, W.Reply>
  for +n: String
  for +why: String
  for +fo: {D3.followed(only, n, M.tool.source(Laws.tool.of(r, n))) == True{} : Bool}
  for +no: {Up.newer(rs, M.hub_of(r), D1.hub.version(M.tool.source(Laws.tool.of(r, n)))) == Up.NewNo{why} : Up.Newer}
  for +e: {P.refuses.doc(P.decide(W.inputs.of(Up.next(only, r, rs), listing, replies))) == b : Bool}
  {b == True{} : Bool}

def failed_stops(b, r, only, rs, listing, replies, n, why, fo, no, e):
  match b:
    case True{}:
      {==}
    case False{}:
      +t : M.Cli = Laws.tool.of(r, n)
      +full = hub_full(M.tool.source(t), M6.fo_full(only, n, M.tool.source(t), fo))
      +own = followed_own(r, only, n, fo)
      +go = M3.mv.stop_empty(Up.next(only, r, rs), listing, replies, e)
      +got : M.Cli = Laws.tool.of(Up.next.model(Up.next(only, r, rs)), n)
      +one : M.Cli = M.Cli{"", "", "", M.Hub{""}}
      +two : M.Cli = M.Cli{"a", "", "", M.Hub{""}}
      Equal.cong(M.Cli, Bool, x => String.is_empty(M.tool.name(x)), two, one,
        Equal.trans(M.Cli, two, got, one,
          Equal.sym(M.Cli, got, two,
            at_read(two, r, only, rs, n, full, failed_pin(two, rs, only, M.hub_of(r), t, why, own, no), go)),
          at_read(one, r, only, rs, n, full, failed_pin(one, rs, only, M.hub_of(r), t, why, own, no), go)))

def Laws.upgrade_tool_refuses(w, n, why, up, fo, no):
  match w:
    case W.World{args, +ledger, +listing, +replies, +ups}:
      match args:
        case W.Args{u, +only, +here}:
          match u:
            case False{}:
              Eq.bit.absurd(&2, {P.refuses(W.World{W.Args{False{}, only, here}, ledger, listing, replies, ups})
                == True{} : Bool}, up)
            case True{}:
              failed_stops(P.refuses(W.World{W.Args{True{}, only, here}, ledger, listing, replies, ups}),
                W.parsed(ledger), only, ups, listing, replies, n, why, fo, no, {==})

# ---------------------------------------------------------------------------
# the ones it does not follow

# what a pin that leaves the tool is
def left.at(+goal: M.Cli, p: Up.Pinned) -> Type:
  match p:
    case Up.Pinned{t, _moved, _says}:
      {t == goal : M.Cli}
    case Up.PinWait{_asks}:
      Empty
    case Up.PinHalt{_why}:
      Empty

# LAW: a fate that leaves the dependency leaves the tool
law left_pin:
  for f: Up.Fate
  for +tn: String
  for +te: String
  for +tb: String
  for +nv: String
  for h: M1.fate.left(f, M.Dep{tn, "", "", M.Hub{nv}})
  left.at(M.Cli{tn, te, tb, M.Hub{nv}}, Up.tool.as(f, M.Cli{tn, te, tb, M.Hub{nv}}))

def left_pin(f, tn, te, tb, nv, h):
  match f:
    case Up.Became{+d, _old, _new, _edits, _moved, _says, _trees}:
      Equal.cong(M.Dep, M.Cli, x => M.Cli{tn, te, tb, M.source.dep(x)}, d, M.Dep{tn, "", "", M.Hub{nv}}, h)
    case Up.Waits{_asks}:
      h
    case Up.Halts{_why}:
      h

# LAW: a tool the upgrade does not follow is left
law stays_pin:
  for sel: Bool
  for +rs: List<&2, Up.Reply>
  for +only: String
  for +hub: String
  for +t: M.Cli
  for +ec: {U.chosen(only, M.tool.name(t)) == sel : Bool}
  for git: {M.source.is_git(M.tool.source(t)) == False{} : Bool}
  for +full: {String.is_empty(M.source.nv(M.tool.source(t))) == False{} : Bool}
  for no: {Bool.and(Bool.and(sel, Bool.not(String.is_empty(D1.hub.version(M.tool.source(t))))),
    Bool.or(Bool.not(String.is_empty(only)),
      String.eq(M.tool.name(t), Named.hub.part(D1.hub.version(M.tool.source(t)))))) == False{} : Bool}
  left.at(t, Up.tool.sel(U.chosen(only, M.tool.name(t)), rs, only, hub, t))

def stays_pin(sel, rs, only, hub, t, ec, git, full, no):
  match sel:
    case False{}:
      %Equal.sym(Bool, U.chosen(only, M.tool.name(t)), False{}, ec) : left.at(t, Up.tool.sel(_, rs, only, hub, t))
      {==}
    case True{}:
      match t:
        case M.Cli{+tn, +te, +tb, src}:
          match src:
            case M.Hub{+nv}:
              +c : M.Cli = M.Cli{tn, te, tb, M.Hub{nv}}
              +d : M.Dep = M.Dep{tn, "", "", M.Hub{nv}}
              +f = Up.dep.one(U.aim(U.chosen(only, tn), M.Hub{nv}), rs, only, hub, d)
              %Equal.sym(Up.Pinned, Up.tool.sel(U.chosen(only, tn), rs, only, hub, c), Up.tool.as(f, c),
                M2.t.as(rs, only, hub, tn, te, tb, nv, ec, full)) : left.at(c, _)
              left_pin(f, tn, te, tb, nv, M1.held_left(True{}, rs, only, hub, tn, "", "", M.Hub{nv}, ec,
                M6.unfollowed_held(True{}, M.Hub{nv}, only, tn, git, no)))
            case M.Git{+url, +rev, +tag, +root, +nar, +vend}:
              +c : M.Cli = M.Cli{tn, te, tb, M.Git{url, rev, tag, root, nar, vend}}
              Eq.bit.absurd2(&1, left.at(c, Up.tool.sel(U.chosen(only, tn), rs, only, hub, c)), git)
            case M.Member{+path, +mn}:
              +c : M.Cli = M.Cli{tn, te, tb, M.Member{path, mn}}
              %Equal.sym(Bool, U.chosen(only, tn), True{}, ec) : left.at(c, Up.tool.sel(_, rs, only, hub, c))
              %Equal.sym(Bool, String.is_empty(mn), False{}, full) : left.at(c, Up.tool.held(_, rs, only, hub, c))
              {==}

# LAW: a tool that is left, in front of the rest, is the one its name finds
law left_hit:
  for +t: M.Cli
  for p: Up.Pinned
  for r: Up.Tools
  for +n: String
  for e: {String.eq(M.tool.name(t), n) == True{} : Bool}
  for h: left.at(t, p)
  {M.tool.find(M1.tools.of(Up.tools.join(p, r)), n) == t : M.Cli}

def left_hit(t, p, r, n, e, h):
  match p r:
    case Up.Pinned{+x, _m, _says} Up.Tools{+ts, _any, _sy, _asks, _bad}:
      %Equal.sym(M.Cli, x, t, h) : {M.tool.find(_ <> ts, n) == t : M.Cli}
      found_first(t, t, ts, M.tool.name(t), n, {==}, e, {==})
    case Up.PinWait{+asks} Up.Tools{+ts, +any, +sy, +more, +bad}:
      Empty.absurd({M.tool.find(M1.tools.of(Up.tools.join(Up.PinWait{asks}, Up.Tools{ts, any, sy, more, bad})), n) == t
        : M.Cli}, h)
    case Up.PinHalt{+why} Up.Tools{+ts, +any, +sy, +more, +bad}:
      Empty.absurd({M.tool.find(M1.tools.of(Up.tools.join(Up.PinHalt{why}, Up.Tools{ts, any, sy, more, bad})), n) == t
        : M.Cli}, h)

# whether a tool is one this upgrade does not follow
def leaves(+only: String, +name: String, +src: M.Source) -> Bool:
  Bool.and(Bool.not(M.source.is_git(src)),
    Bool.and(Bool.not(String.is_empty(M.source.nv(src))), Bool.not(D3.followed(only, name, src))))

# LAW: one tool of the walk
law left_step:
  for hit: Bool
  for +rs: List<&2, Up.Reply>
  for +only: String
  for +hub: String
  for +t: M.Cli
  for +ts: List<&2, M.Cli>
  for +n: String
  for +e: {String.eq(M.tool.name(t), n) == hit : Bool}
  for +un: {leaves(only, n, M.tool.source(M.tool.find.pick(hit, t, M.tool.find(ts, n)))) == True{} : Bool}
  for ih: {leaves(only, n, M.tool.source(M.tool.find(ts, n))) == True{} : Bool} ->
    {M.tool.find(M1.tools.of(Up.tools.walk(rs, only, hub, ts)), n) == M.tool.find(ts, n) : M.Cli}
  {M.tool.find(M1.tools.of(Up.tools.join(Up.tool.sel(U.chosen(only, M.tool.name(t)), rs, only, hub, t),
    Up.tools.walk(rs, only, hub, ts))), n) == M.tool.find.pick(hit, t, M.tool.find(ts, n)) : M.Cli}

def left_step(hit, rs, only, hub, t, ts, n, e, un, ih):
  match hit:
    case True{}:
      +src = M.tool.source(t)
      +git = Eq.and.left(Bool.not(M.source.is_git(src)), Bool.and(Bool.not(String.is_empty(M.source.nv(src))),
        Bool.not(D3.followed(only, n, src))), un)
      +rest = Eq.and.right(Bool.not(M.source.is_git(src)), Bool.and(Bool.not(String.is_empty(M.source.nv(src))),
        Bool.not(D3.followed(only, n, src))), un)
      +full = Eq.and.left(Bool.not(String.is_empty(M.source.nv(src))), Bool.not(D3.followed(only, n, src)), rest)
      +no = Eq.and.right(Bool.not(String.is_empty(M.source.nv(src))), Bool.not(D3.followed(only, n, src)), rest)
      left_hit(t, Up.tool.sel(U.chosen(only, M.tool.name(t)), rs, only, hub, t), Up.tools.walk(rs, only, hub, ts), n, e,
        stays_pin(U.chosen(only, M.tool.name(t)), rs, only, hub, t, {==}, Eq.not.true(M.source.is_git(src), git),
          Eq.not.true(String.is_empty(M.source.nv(src)), full),
          Equal.trans(Bool, D3.followed(only, M.tool.name(t), src), D3.followed(only, n, src), False{},
            Equal.cong(String, Bool, x => D3.followed(only, x, src), M.tool.name(t), n,
              Str.string_eq_true(M.tool.name(t), n, e)), Eq.not.true(D3.followed(only, n, src), no))))
    case False{}:
      +pin = Up.tool.sel(U.chosen(only, M.tool.name(t)), rs, only, hub, t)
      Equal.trans(M.Cli, M.tool.find(M1.tools.of(Up.tools.join(pin, Up.tools.walk(rs, only, hub, ts))), n),
        M.tool.find(M1.tools.of(Up.tools.walk(rs, only, hub, ts)), n), M.tool.find(ts, n),
        Only.tjoin_skip(pin, Up.tools.walk(rs, only, hub, ts), M.tool.name(t), n,
          M2.sel_name(U.chosen(only, M.tool.name(t)), rs, only, hub, t), e), ih(un))

# LAW: the walk leaves it
law left_walk:
  for +rs: List<&2, Up.Reply>
  for +only: String
  for +hub: String
  for ts: List<&2, M.Cli>
  for +n: String
  for un: {leaves(only, n, M.tool.source(M.tool.find(ts, n))) == True{} : Bool}
  {M.tool.find(M1.tools.of(Up.tools.walk(rs, only, hub, ts)), n) == M.tool.find(ts, n) : M.Cli}

def left_walk(rs, only, hub, ts, n, un):
  match ts:
    case []:
      {==}
    case +t <> +tl:
      left_step(String.eq(M.tool.name(t), n), rs, only, hub, t, tl, n, {==}, un,
        a => left_walk(rs, only, hub, tl, n, a))

# LAW: and so does the upgrade
law left_read:
  for +only: String
  for r: M.Read
  for +rs: List<&2, Up.Reply>
  for +n: String
  for un: {leaves(only, n, M.tool.source(Laws.tool.of(r, n))) == True{} : Bool}
  {Laws.tool.of(Up.next.model(Up.next(only, r, rs)), n) == Laws.tool.of(r, n) : M.Cli}

def left_read(only, r, rs, n, un):
  match r:
    case M.Bad{_why}:
      {==}
    case M.Good{m}:
      match m:
        case M.Manifest{+name, +entry, +bin, +hub, +pa, +pv, +ds, +ts}:
          M1.next_kept(M.Cli, x => Laws.tool.of(x, n), only, rs, name, entry, bin, hub, pa, pv, ds, ts,
            left_walk(rs, only, M.hub.or(hub), ts, n, un))

# LAW: three premises as one
law leaves_all:
  for a: Bool
  for b: Bool
  for c: Bool
  for ea: {a == False{} : Bool}
  for eb: {b == False{} : Bool}
  for ec: {c == False{} : Bool}
  {Bool.and(Bool.not(a), Bool.and(Bool.not(b), Bool.not(c))) == True{} : Bool}

def leaves_all(a, b, c, ea, eb, ec):
  %Equal.sym(Bool, a, False{}, ea) : {Bool.and(Bool.not(_), Bool.and(Bool.not(b), Bool.not(c))) == True{} : Bool}
  %Equal.sym(Bool, b, False{}, eb) : {Bool.and(Bool.not(_), Bool.not(c)) == True{} : Bool}
  %Equal.sym(Bool, c, False{}, ec) : {Bool.not(_) == True{} : Bool}
  {==}

def Laws.upgrade_tool_stays(w, n, up, hub, named, no):
  match w:
    case W.World{args, +ledger, +listing, +replies, +ups}:
      match args:
        case W.Args{u, +only, +here}:
          match u:
            case False{}:
              +w0 : W.World = W.World{W.Args{False{}, only, here}, ledger, listing, replies, ups}
              Eq.bit.absurd(&2, {Laws.tool.of(P.ledger.next(w0), n) == Laws.tool.was(w0, n) : M.Cli}, up)
            case True{}:
              +src = M.tool.source(Laws.tool.of(W.parsed(ledger), n))
              left_read(only, W.parsed(ledger), ups, n, leaves_all(M.source.is_git(src),
                String.is_empty(M.source.nv(src)), D3.followed(only, n, src), hub, named, no))
