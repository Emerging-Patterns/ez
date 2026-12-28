# proofs of laws/UpgradeMovesHub.bend
import Base
import ../src/check/eq.bend as Eq
import ../src/check/str.bend as Str
import ../src/ez/named.bend as Named
import ../src/hub/newest.bend as New
import ../src/ledger/manifest.bend as M
import ../src/ledger/render.bend as Rend
import ../src/ledger/upgrade.bend as U
import ../src/lock/lock.bend as L
import ../src/lock/plan.bend as P
import ../src/lock/world.bend as W
import ../src/lock/up.bend as Up
import ../src/add/world.bend as A
import ../src/pkg/pkg.bend as K
import ../laws/UpgradeMovesHub.bend as Laws
import ../laws/defs/LockInputs.bend as D1
import ../laws/defs/WorldAfterLock.bend as D2
import ./UpgradeOnlyNamedPackage.bend as Only
import ./lemmas/LockPlannerFacts.bend as M2
import ./lemmas/PlanEffectFacts.bend as M3
import ./lemmas/UpgradeFinished.bend as M4
import ./lemmas/UpgradeKeepsNames.bend as M1
import ./lemmas/UpgradeMoves.bend as M5

# ---------------------------------------------------------------------------
# what `followed` says of an entry

# LAW: it was asked about
law fo_chosen:
  for +only: String
  for +name: String
  for +src: M.Source
  for fo: {Laws.followed(only, name, src) == True{} : Bool}
  {U.chosen(only, name) == True{} : Bool}

def fo_chosen(only, name, src, fo):
  Eq.and.left(U.chosen(only, name), Bool.not(String.is_empty(D1.hub.version(src))),
    Eq.and.left(Bool.and(U.chosen(only, name), Bool.not(String.is_empty(D1.hub.version(src)))),
      Bool.or(Bool.not(String.is_empty(only)), String.eq(name, Named.hub.part(D1.hub.version(src)))), fo))

# LAW: it is at a hub version
law fo_full:
  for +only: String
  for +name: String
  for +src: M.Source
  for fo: {Laws.followed(only, name, src) == True{} : Bool}
  {String.is_empty(D1.hub.version(src)) == False{} : Bool}

def fo_full(only, name, src, fo):
  Eq.not.true(String.is_empty(D1.hub.version(src)),
    Eq.and.right(U.chosen(only, name), Bool.not(String.is_empty(D1.hub.version(src))),
      Eq.and.left(Bool.and(U.chosen(only, name), Bool.not(String.is_empty(D1.hub.version(src)))),
        Bool.or(Bool.not(String.is_empty(only)), String.eq(name, Named.hub.part(D1.hub.version(src)))), fo)))

# LAW: and `--package` names it, or it has its package's name
law fo_named:
  for +only: String
  for +name: String
  for +src: M.Source
  for fo: {Laws.followed(only, name, src) == True{} : Bool}
  {Bool.or(Bool.not(String.is_empty(only)), String.eq(name, Named.hub.part(D1.hub.version(src)))) == True{} : Bool}

def fo_named(only, name, src, fo):
  Eq.and.right(Bool.and(U.chosen(only, name), Bool.not(String.is_empty(D1.hub.version(src)))),
    Bool.or(Bool.not(String.is_empty(only)), String.eq(name, Named.hub.part(D1.hub.version(src)))), fo)

# ---------------------------------------------------------------------------
# what the hub's answer makes of one dependency

# LAW: the search for a newer version, once the hub answered
law newer_said:
  for +rs: List<&2, Up.Reply>
  for +hub: String
  for +was: String
  for +text: String
  for +nv: String
  for +hash: String
  for said: {Up.text.said(rs, Up.HubName{hub, Named.hub.part(was)}) == Up.Said{text} : Up.Said}
  for newest: {New.latest(text) == New.Latest{nv, hash} : New.Latest}
  {Up.newer(rs, hub, was) == Up.newer.other(String.eq(nv, was), rs, hub, Named.hub.part(was), nv, hash) : Up.Newer}

def newer_said(rs, hub, was, text, nv, hash, said, newest):
  %Equal.sym(Up.Said, Up.text.said(rs, Up.HubName{hub, Named.hub.part(was)}), Up.Said{text}, said)
    : {Up.newer.said(_, rs, hub, was) == Up.newer.other(String.eq(nv, was), rs, hub, Named.hub.part(was), nv, hash)
      : Up.Newer}
  %Equal.sym(New.Latest, New.latest(text), New.Latest{nv, hash}, newest)
    : {Up.newer.latest(_, rs, hub, was) == Up.newer.other(String.eq(nv, was), rs, hub, Named.hub.part(was), nv, hash)
      : Up.Newer}
  {==}

def Laws.newest_is_named(rs, hub, was, text, nv, hash, said, newest, other, bad):
  %Equal.sym(Up.Newer, Up.newer(rs, hub, was),
    Up.newer.other(String.eq(nv, was), rs, hub, Named.hub.part(was), nv, hash),
    newer_said(rs, hub, was, text, nv, hash, said, newest))
    : {_ == Up.NewNo{"ez: the hub at " ++ hub ++ " did not say which version of " ++ Named.hub.part(was) ++
      " is the newest"} : Up.Newer}
  %Equal.sym(Bool, String.eq(nv, was), False{}, other)
    : {Up.newer.other(_, rs, hub, Named.hub.part(was), nv, hash)
      == Up.NewNo{"ez: the hub at " ++ hub ++ " did not say which version of " ++ Named.hub.part(was) ++
        " is the newest"} : Up.Newer}
  %Equal.sym(Bool, Up.newer.ok(Named.hub.part(was), nv, hash), False{}, bad)
    : {Up.newer.named(_, rs, hub, Named.hub.part(was), nv, hash)
      == Up.NewNo{"ez: the hub at " ++ hub ++ " did not say which version of " ++ Named.hub.part(was) ++
        " is the newest"} : Up.Newer}
  {==}

# LAW: one that comes to a version reaches that version
law live_version:
  for got: Up.Newer
  for +dep: M.Dep
  for +was: String
  for +nv: String
  for +hash: String
  for t: M2.nt.at(got, nv, hash)
  {M5.mv.live(M5.Version{}, Up.dep.newer(got, dep, was), nv, dep) == True{} : Bool}

def live_version(got, dep, was, nv, _hash, t):
  match got:
    case Up.Newest{}:
      Empty.absurd({M5.mv.live(M5.Version{}, Up.dep.newer(Up.Newest{}, dep, was), nv, dep) == True{} : Bool}, t)
    case Up.Newer{+v, _h, _entry}:
      match dep:
        case M.Dep{_n, _o, _e, _s}:
          (ev, _eh) = t
          %Equal.sym(String, v, nv, ev) : {Bool.and(String.eq(_, nv), True{}) == True{} : Bool}
          %Equal.sym(Bool, String.eq(nv, nv), True{}, Eq.string_eq_self(nv)) : {Bool.and(_, True{}) == True{} : Bool}
          {==}
    case Up.NewAsk{_ask}:
      {==}
    case Up.NewNo{_why}:
      {==}

# LAW: and its hash
law live_hash:
  for got: Up.Newer
  for +dep: M.Dep
  for +was: String
  for +nv: String
  for +hash: String
  for t: M2.nt.at(got, nv, hash)
  {M5.mv.live(M5.Hash{}, Up.dep.newer(got, dep, was), hash, dep) == True{} : Bool}

def live_hash(got, dep, was, _nv, hash, t):
  match got:
    case Up.Newest{}:
      Empty.absurd({M5.mv.live(M5.Hash{}, Up.dep.newer(Up.Newest{}, dep, was), hash, dep) == True{} : Bool}, t)
    case Up.Newer{_v, +h, _entry}:
      match dep:
        case M.Dep{_n, _o, _e, _s}:
          (_ev, eh) = t
          %Equal.sym(String, h, hash, eh) : {Bool.and(String.eq(_, hash), True{}) == True{} : Bool}
          %Equal.sym(Bool, String.eq(hash, hash), True{}, Eq.string_eq_self(hash))
            : {Bool.and(_, True{}) == True{} : Bool}
          {==}
    case Up.NewAsk{_ask}:
      {==}
    case Up.NewNo{_why}:
      {==}

# LAW: a dependency is at the version the hub names newest, there already or
# moved to it
law live_other:
  for same: Bool
  for +rs: List<&2, Up.Reply>
  for +hub: String
  for +d: M.Dep
  for +nv: String
  for +hash: String
  for es: {String.eq(nv, D1.hub.version(M.source.dep(d))) == same : Bool}
  {M5.mv.live(M5.Version{}, Up.dep.newer(Up.newer.other(same, rs, hub, Named.hub.part(D1.hub.version(M.source.dep(d))),
    nv,
    hash), d, D1.hub.version(M.source.dep(d))), nv, d) == True{} : Bool}

def live_other(same, rs, hub, d, nv, hash, es):
  match same:
    case True{}:
      %Equal.sym(String, nv, D1.hub.version(M.source.dep(d)), Str.string_eq_true(nv, D1.hub.version(M.source.dep(d)),
        es))
        : {Bool.and(String.eq(D1.hub.version(M.source.dep(d)), _), String.eq(D1.hub.version(M.source.dep(d)), _))
          == True{} : Bool}
      %Equal.sym(Bool, String.eq(D1.hub.version(M.source.dep(d)), D1.hub.version(M.source.dep(d))), True{},
        Eq.string_eq_self(D1.hub.version(M.source.dep(d))))
        : {Bool.and(_, _) == True{} : Bool}
      {==}
    case False{}:
      live_version(Up.newer.named(Up.newer.ok(Named.hub.part(D1.hub.version(M.source.dep(d))), nv, hash), rs, hub,
        Named.hub.part(D1.hub.version(M.source.dep(d))), nv, hash), d, D1.hub.version(M.source.dep(d)), nv, hash,
        M2.nt.named(Up.newer.ok(Named.hub.part(D1.hub.version(M.source.dep(d))), nv, hash), rs, hub,
          Named.hub.part(D1.hub.version(M.source.dep(d))), nv, hash))

# LAW: so is one that is followed, once the hub answered
law followed_live:
  for +rs: List<&2, Up.Reply>
  for +only: String
  for +hub: String
  for +d: M.Dep
  for +text: String
  for +nv: String
  for +hash: String
  for +fo: {Laws.followed(only, M.dep.name(d), M.source.dep(d)) == True{} : Bool}
  for said: {Up.text.said(rs, Up.HubName{hub, Named.hub.part(D1.hub.version(M.source.dep(d)))}) == Up.Said{text}
    : Up.Said}
  for newest: {New.latest(text) == New.Latest{nv, hash} : New.Latest}
  {M5.mv.live(M5.Version{}, Up.dep.one(U.aim(U.chosen(only, M.dep.name(d)), M.source.dep(d)), rs, only, hub, d), nv, d)
    == True{} : Bool}

# LAW: one that is followed becomes what the search for a newer version says
law followed_one:
  for +rs: List<&2, Up.Reply>
  for +only: String
  for +hub: String
  for +d: M.Dep
  for +fo: {Laws.followed(only, M.dep.name(d), M.source.dep(d)) == True{} : Bool}
  {Up.dep.one(U.aim(U.chosen(only, M.dep.name(d)), M.source.dep(d)), rs, only, hub, d)
    == Up.dep.newer(Up.newer(rs, hub, D1.hub.version(M.source.dep(d))), d, D1.hub.version(M.source.dep(d))) : Up.Fate}

def followed_one(rs, only, hub, d, fo):
  match d:
    case M.Dep{+hn, +hh, +he, +src}:
      match src:
        case M.Hub{+was}:
          M2.one_newer(rs, only, hub, hn, hh, he, was, fo_chosen(only, hn, M.Hub{was}, fo),
            fo_named(only, hn, M.Hub{was}, fo), fo_full(only, hn, M.Hub{was}, fo))
        case M.Git{+url, +rev, +tag, +root, +nar, +vend}:
          +g : M.Dep = M.Dep{hn, hh, he, M.Git{url, rev, tag, root, nar, vend}}
          Eq.bit.absurd2(&2, {Up.dep.one(U.aim(U.chosen(only, hn), M.source.dep(g)), rs, only, hub, g)
            == Up.dep.newer(Up.newer(rs, hub, ""), g, "") : Up.Fate},
            fo_full(only, hn, M.Git{url, rev, tag, root, nar, vend}, fo))
        case M.Member{+mp, +mn}:
          +g : M.Dep = M.Dep{hn, hh, he, M.Member{mp, mn}}
          Eq.bit.absurd2(&2, {Up.dep.one(U.aim(U.chosen(only, hn), M.source.dep(g)), rs, only, hub, g)
            == Up.dep.newer(Up.newer(rs, hub, ""), g, "") : Up.Fate}, fo_full(only, hn, M.Member{mp, mn}, fo))

def followed_live(rs, only, hub, d, text, nv, hash, fo, said, newest):
  %Equal.sym(Up.Fate, Up.dep.one(U.aim(U.chosen(only, M.dep.name(d)), M.source.dep(d)), rs, only, hub, d),
    Up.dep.newer(Up.newer(rs, hub, D1.hub.version(M.source.dep(d))), d, D1.hub.version(M.source.dep(d))),
    followed_one(rs, only, hub, d, fo)) : {M5.mv.live(M5.Version{}, _, nv, d) == True{} : Bool}
  %Equal.sym(Up.Newer, Up.newer(rs, hub, D1.hub.version(M.source.dep(d))),
    Up.newer.other(String.eq(nv, D1.hub.version(M.source.dep(d))), rs, hub,
      Named.hub.part(D1.hub.version(M.source.dep(d))), nv, hash),
    newer_said(rs, hub, D1.hub.version(M.source.dep(d)), text, nv, hash, said, newest))
    : {M5.mv.live(M5.Version{}, Up.dep.newer(_, d, D1.hub.version(M.source.dep(d))), nv, d) == True{} : Bool}
  live_other(String.eq(nv, D1.hub.version(M.source.dep(d))), rs, hub, d, nv, hash, {==})

# LAW: the search for a newer version, when the hub names another one
law newer_other:
  for +rs: List<&2, Up.Reply>
  for +hub: String
  for +was: String
  for +text: String
  for +nv: String
  for +hash: String
  for said: {Up.text.said(rs, Up.HubName{hub, Named.hub.part(was)}) == Up.Said{text} : Up.Said}
  for newest: {New.latest(text) == New.Latest{nv, hash} : New.Latest}
  for other: {String.eq(nv, was) == False{} : Bool}
  {Up.newer(rs, hub, was)
    == Up.newer.named(Up.newer.ok(Named.hub.part(was), nv, hash), rs, hub, Named.hub.part(was), nv, hash) : Up.Newer}

def newer_other(rs, hub, was, text, nv, hash, said, newest, other):
  Equal.trans(Up.Newer, Up.newer(rs, hub, was),
    Up.newer.other(String.eq(nv, was), rs, hub, Named.hub.part(was), nv, hash),
    Up.newer.named(Up.newer.ok(Named.hub.part(was), nv, hash), rs, hub, Named.hub.part(was), nv, hash),
    newer_said(rs, hub, was, text, nv, hash, said, newest),
    Equal.cong(Bool, Up.Newer, x => Up.newer.other(x, rs, hub, Named.hub.part(was), nv, hash), String.eq(nv, was),
      False{}, other))

# LAW: so one that is followed, and is not at that version, becomes what
# asking for it comes to
law followed_other:
  for +rs: List<&2, Up.Reply>
  for +only: String
  for +hub: String
  for +d: M.Dep
  for +text: String
  for +nv: String
  for +hash: String
  for fo: {Laws.followed(only, M.dep.name(d), M.source.dep(d)) == True{} : Bool}
  for said: {Up.text.said(rs, Up.HubName{hub, Named.hub.part(D1.hub.version(M.source.dep(d)))}) == Up.Said{text}
    : Up.Said}
  for newest: {New.latest(text) == New.Latest{nv, hash} : New.Latest}
  for other: {String.eq(nv, D1.hub.version(M.source.dep(d))) == False{} : Bool}
  {Up.dep.one(U.aim(U.chosen(only, M.dep.name(d)), M.source.dep(d)), rs, only, hub, d)
    == Up.dep.newer(Up.newer.named(Up.newer.ok(Named.hub.part(D1.hub.version(M.source.dep(d))), nv, hash), rs, hub,
      Named.hub.part(D1.hub.version(M.source.dep(d))), nv, hash), d, D1.hub.version(M.source.dep(d))) : Up.Fate}

def followed_other(rs, only, hub, d, text, nv, hash, fo, said, newest, other):
  Equal.trans(Up.Fate, Up.dep.one(U.aim(U.chosen(only, M.dep.name(d)), M.source.dep(d)), rs, only, hub, d),
    Up.dep.newer(Up.newer(rs, hub, D1.hub.version(M.source.dep(d))), d, D1.hub.version(M.source.dep(d))),
    Up.dep.newer(Up.newer.named(Up.newer.ok(Named.hub.part(D1.hub.version(M.source.dep(d))), nv, hash), rs, hub,
      Named.hub.part(D1.hub.version(M.source.dep(d))), nv, hash), d, D1.hub.version(M.source.dep(d))),
    followed_one(rs, only, hub, d, fo),
    Equal.cong(Up.Newer, Up.Fate, x => Up.dep.newer(x, d, D1.hub.version(M.source.dep(d))),
      Up.newer(rs, hub, D1.hub.version(M.source.dep(d))),
      Up.newer.named(Up.newer.ok(Named.hub.part(D1.hub.version(M.source.dep(d))), nv, hash), rs, hub,
        Named.hub.part(D1.hub.version(M.source.dep(d))), nv, hash),
      newer_other(rs, hub, D1.hub.version(M.source.dep(d)), text, nv, hash, said, newest, other)))

# LAW: the entry of a name `followed` holds of has that name
law followed_here:
  for +r: M.Read
  for +only: String
  for +n: String
  for +fo: {Laws.followed(only, n, M.source.dep(M.dep(r, n))) == True{} : Bool}
  {Laws.followed(only, M.dep.name(M.dep(r, n)), M.source.dep(M.dep(r, n))) == True{} : Bool}

def followed_here(r, only, n, fo):
  Equal.trans(Bool, Laws.followed(only, M.dep.name(M.dep(r, n)), M.source.dep(M.dep(r, n))),
    Laws.followed(only, n, M.source.dep(M.dep(r, n))), True{},
    Equal.cong(String, Bool, x => Laws.followed(only, x, M.source.dep(M.dep(r, n))), M.dep.name(M.dep(r, n)), n,
      M5.mv.hub_named(r, n, fo_full(only, n, M.source.dep(M.dep(r, n)), fo))), fo)

# ---------------------------------------------------------------------------
# the laws over the ledger the upgrade leaves

def Laws.upgrade_hub_newest(w, n, text, nv, hash, up, fo, said, newest, ok):
  match w:
    case W.World{args, +ledger, +listing, +replies, +ups}:
      match args:
        case W.Args{u, +only, +here}:
          match u:
            case False{}:
              Eq.bit.absurd(&2, {D1.hub.version(M.source.dep(M.dep(P.ledger.next(W.World{W.Args{False{}, only, here},
                ledger,
                listing, replies, ups}), n))) == nv : String}, up)
            case True{}:
              Str.string_eq_true(D1.hub.version(M.source.dep(M5.mv.dep(Up.next(only, W.parsed(ledger), ups), n))), nv,
                M5.mv.reach_top(M5.Version{}, W.parsed(ledger), only, ups, n, nv,
                  M5.mv.hub_good(W.parsed(ledger), n, fo_full(only, n, M.source.dep(M.dep(W.parsed(ledger), n)), fo)),
                  followed_live(ups, only, M.hub_of(W.parsed(ledger)), M.dep(W.parsed(ledger), n), text, nv, hash,
                    followed_here(W.parsed(ledger), only, n, fo), said, newest),
                  M3.mv.stop_empty(Up.next(only, W.parsed(ledger), ups), listing, replies, ok)))

def Laws.upgrade_hub_hash(w, n, text, nv, hash, up, fo, said, newest, other, ok):
  match w:
    case W.World{args, +ledger, +listing, +replies, +ups}:
      match args:
        case W.Args{u, +only, +here}:
          match u:
            case False{}:
              Eq.bit.absurd(&2, {M.dep.hash(M.dep(P.ledger.next(W.World{W.Args{False{}, only, here}, ledger, listing,
                replies, ups}), n)) == hash : String}, up)
            case True{}:
              +was = D1.hub.version(M.source.dep(M.dep(W.parsed(ledger), n)))
              +ok2 = Up.newer.ok(Named.hub.part(was), nv, hash)
              +got = Up.newer.named(ok2, ups, M.hub_of(W.parsed(ledger)), Named.hub.part(was), nv, hash)
              Str.string_eq_true(M.dep.hash(M5.mv.dep(Up.next(only, W.parsed(ledger), ups), n)), hash,
                M5.mv.reach_top(M5.Hash{}, W.parsed(ledger), only, ups, n, hash,
                  M5.mv.hub_good(W.parsed(ledger), n, fo_full(only, n, M.source.dep(M.dep(W.parsed(ledger), n)), fo)),
                  Equal.trans(Bool, M5.mv.live(M5.Hash{}, Up.dep.one(U.aim(U.chosen(only,
                    M.dep.name(M.dep(W.parsed(ledger), n))),
                    M.source.dep(M.dep(W.parsed(ledger),
                      n))), ups, only, M.hub_of(W.parsed(ledger)), M.dep(W.parsed(ledger), n)), hash,
                    M.dep(W.parsed(ledger), n)), M5.mv.live(M5.Hash{}, Up.dep.newer(got, M.dep(W.parsed(ledger), n),
                      was), hash, M.dep(W.parsed(ledger), n)),
                    True{},
                    Equal.cong(Up.Fate, Bool, x => M5.mv.live(M5.Hash{}, x, hash, M.dep(W.parsed(ledger), n)),
                      Up.dep.one(U.aim(U.chosen(only, M.dep.name(M.dep(W.parsed(ledger), n))),
                        M.source.dep(M.dep(W.parsed(ledger), n))), ups, only,
                        M.hub_of(W.parsed(ledger)), M.dep(W.parsed(ledger),
                          n)), Up.dep.newer(got, M.dep(W.parsed(ledger), n), was),
                      followed_other(ups, only, M.hub_of(W.parsed(ledger)), M.dep(W.parsed(ledger), n), text, nv, hash,
                        followed_here(W.parsed(ledger), only, n, fo), said, newest, other)),
                    live_hash(got, M.dep(W.parsed(ledger), n), was, nv, hash,
                      M2.nt.named(ok2, ups, M.hub_of(W.parsed(ledger)), Named.hub.part(was), nv, hash))),
                  M3.mv.stop_empty(Up.next(only, W.parsed(ledger), ups), listing, replies, ok)))

def Laws.upgrade_hub_refuses(w, n, why, up, fo, no):
  match w:
    case W.World{args, +ledger, +listing, +replies, +ups}:
      match args:
        case W.Args{u, +only, +here}:
          match u:
            case False{}:
              Eq.bit.absurd(&2, {P.refuses(W.World{W.Args{False{}, only, here}, ledger, listing, replies, ups})
                == True{}
                : Bool}, up)
            case True{}:
              +was = D1.hub.version(M.source.dep(M.dep(W.parsed(ledger), n)))
              M5.mv.refuses_top(W.parsed(ledger), only, ups, listing, replies, n,
                M5.mv.hub_good(W.parsed(ledger), n, fo_full(only, n, M.source.dep(M.dep(W.parsed(ledger), n)), fo)),
                Equal.trans(Bool, M5.mv.halts(Up.dep.one(U.aim(U.chosen(only, M.dep.name(M.dep(W.parsed(ledger), n))),
                  M.source.dep(M.dep(W.parsed(ledger),
                    n))), ups, only, M.hub_of(W.parsed(ledger)), M.dep(W.parsed(ledger), n))),
                  M5.mv.halts(Up.dep.newer(Up.newer(ups, M.hub_of(W.parsed(ledger)), was), M.dep(W.parsed(ledger), n),
                    was)), True{},
                  Equal.cong(Up.Fate, Bool, x => M5.mv.halts(x),
                    Up.dep.one(U.aim(U.chosen(only, M.dep.name(M.dep(W.parsed(ledger), n))),
                      M.source.dep(M.dep(W.parsed(ledger), n))), ups, only,
                      M.hub_of(W.parsed(ledger)), M.dep(W.parsed(ledger), n)),
                    Up.dep.newer(Up.newer(ups, M.hub_of(W.parsed(ledger)), was), M.dep(W.parsed(ledger), n), was),
                    followed_one(ups, only, M.hub_of(W.parsed(ledger)), M.dep(W.parsed(ledger), n),
                      followed_here(W.parsed(ledger), only, n, fo))),
                  Equal.cong(Up.Newer, Bool, x => M5.mv.halts(Up.dep.newer(x, M.dep(W.parsed(ledger), n), was)),
                    Up.newer(ups, M.hub_of(W.parsed(ledger)), was), Up.NewNo{why}, no)))

# ---------------------------------------------------------------------------
# the ones it does not follow

# LAW: a version that is not followed is none
law unfollowed_none:
  for named: Bool
  for +nv: String
  for no: {Bool.and(Bool.not(String.is_empty(nv)), named) == False{} : Bool}
  {String.is_empty(Bool.pick(String, named, nv, "")) == True{} : Bool}

def unfollowed_none(named, nv, no):
  match named:
    case True{}:
      match nv:
        case SNil{}:
          {==}
        case SCon{_h, _t}:
          Eq.bit.absurd2(&2, {False{} == True{} : Bool}, no)
    case False{}:
      {==}

# LAW: one that is not followed is held
law unfollowed_held:
  for sel: Bool
  for src: M.Source
  for +only: String
  for +name: String
  for hub: {M.source.is_git(src) == False{} : Bool}
  for no: {Bool.and(Bool.and(sel, Bool.not(String.is_empty(D1.hub.version(src)))),
    Bool.or(Bool.not(String.is_empty(only)), String.eq(name, Named.hub.part(D1.hub.version(src))))) == False{} : Bool}
  {M1.held.at(sel, src, String.is_empty(only), name) == True{} : Bool}

def unfollowed_held(sel, src, only, name, hub, no):
  match sel:
    case True{}:
      match src:
        case M.Hub{+nv}:
          unfollowed_none(Bool.or(Bool.not(String.is_empty(only)), String.eq(name, Named.hub.part(nv))), nv, no)
        case M.Git{_url, _rev, _tag, _root, _nar, _vend}:
          Eq.bit.absurd2(&2, {False{} == True{} : Bool}, hub)
        case M.Member{_path, _nv}:
          {==}
    case False{}:
      {==}

law stays_read:
  for +only: String
  for r: M.Read
  for +rs: List<&2, Up.Reply>
  for +n: String
  for hub: {M.source.is_git(M.source.dep(M.dep(r, n))) == False{} : Bool}
  for no: {Laws.followed(only, n, M.source.dep(M.dep(r, n))) == False{} : Bool}
  {M.dep(Up.next.model(Up.next(only, r, rs)), n) == M.dep(r, n) : M.Dep}

def stays_read(only, r, rs, n, hub, no):
  match r:
    case M.Bad{_why}:
      {==}
    case M.Good{m}:
      match m:
        case M.Manifest{+pn, +pe, +pb, +hb, +hbpa, +hbpv, +ods, +ots}:
          M1.next_kept(M.Dep, x => M.dep(x, n), only, rs, pn, pe, pb, hb, hbpa, hbpv, ods, ots,
            M1.find_walk(rs, only, M.hub.or(hb), ods, n,
              unfollowed_held(U.chosen(only, n), M.source.dep(M.find(ods, n)), only, n, hub, no)))

def Laws.upgrade_hub_stays(w, n, up, hub, no):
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
              stays_read(only, W.parsed(ledger), ups, n, hub, no)

# ---------------------------------------------------------------------------
# the import lines that move with it. A dependency that is followed, and is
# not at the newest version, waits, refuses, or moves its imports; so does the
# walk, and an upgrade that does not stop is the walk's.

# LAW: `or` groups either way
law or_assoc:
  for a: Bool
  for b: Bool
  for +c: Bool
  {Bool.or(a, Bool.or(b, c)) == Bool.or(Bool.or(a, b), c) : Bool}

def or_assoc(a, b, _c):
  match a b:
    case True{} _:
      {==}
    case False{} _:
      {==}

# LAW: a move is kept by moves before it
law moves_append:
  for xs: List<&2, U.Swap>
  for +ys: List<&2, U.Swap>
  for +a: String
  for +b: String
  {Laws.moves(List.append(&2, U.Swap, xs, ys), a, b) == Bool.or(Laws.moves(xs, a, b), Laws.moves(ys, a, b)) : Bool}

def moves_append(xs, ys, a, b):
  match xs:
    case []:
      {==}
    case U.Swap{+o, +n} <> +t:
      +hit = Bool.and(String.eq(o, a), String.eq(n, b))
      Equal.trans(Bool, Bool.or(hit, Laws.moves(List.append(&2, U.Swap, t, ys), a, b)),
        Bool.or(hit, Bool.or(Laws.moves(t, a, b), Laws.moves(ys, a, b))),
        Bool.or(Bool.or(hit, Laws.moves(t, a, b)), Laws.moves(ys, a, b)),
        Equal.cong(Bool, Bool, x => Bool.or(hit, x), Laws.moves(List.append(&2, U.Swap, t, ys), a, b),
          Bool.or(Laws.moves(t, a, b), Laws.moves(ys, a, b)), moves_append(t, ys, a, b)),
        or_assoc(hit, Laws.moves(t, a, b), Laws.moves(ys, a, b)))

# whether a fate that neither waits nor refuses moves the lines that name `a`
# to `b`
def fate.moves(f: Up.Fate, +a: String, +b: String) -> Type:
  match f:
    case Up.Became{_d, _old, _new, edits, _m, _says, _trees}:
      {Laws.moves(edits, a, b) == True{} : Bool}
    case Up.Waits{asks}:
      {List.is_empty(&2, Up.Ask, asks) == False{} : Bool}
    case Up.Halts{_why}:
      Unit

# and whether a walk does
def walk.moves(dd: Up.Deps, +a: String, +b: String) -> Type:
  Up.Deps{_ds, _ss, es, _m, _sy, _tr, asks, bad} = dd
  {asks == [] : List<&2, Up.Ask>} -> {String.is_empty(bad) == True{} : Bool} ->
    {Laws.moves(es, a, b) == True{} : Bool}

# LAW: one that does, in front of the rest
law moves_hit:
  for f: Up.Fate
  for rest: Up.Deps
  for +a: String
  for +b: String
  for h: fate.moves(f, a, b)
  walk.moves(Up.deps.join(f, rest), a, b)

def moves_hit(f, rest, a, b, h):
  match f rest:
    case Up.Became{_d, _o, _n, +edits, _m, _says, _trees} Up.Deps{_ds, _ss, +es, _any, _sy, _tr, _asks, _bad}:
      _ea => _eb => Equal.trans(Bool, Laws.moves(List.append(&2, U.Swap, edits, es), a, b),
        Bool.or(Laws.moves(edits, a, b), Laws.moves(es, a, b)), True{}, moves_append(edits, es, a, b),
        M2.mv.or_l(Laws.moves(edits, a, b), Laws.moves(es, a, b), h))
    case Up.Waits{[]} Up.Deps{_ds, _ss, +es, _any, _sy, _tr, _asks, _bad}:
      _ea => _eb => Eq.bit.absurd2(&2, {Laws.moves(es, a, b) == True{} : Bool}, h)
    case Up.Waits{+q <> +qs} Up.Deps{_ds, _ss, +es, _any, _sy, _tr, +asks, _bad}:
      ea => _eb => Eq.bit.absurd(&2, {Laws.moves(es, a, b) == True{} : Bool},
        Equal.cong(List<&2, Up.Ask>, Bool, xs => List.is_empty(&2, Up.Ask, xs),
          q <> List.append(&2, Up.Ask, qs, asks), [], ea))
    case Up.Halts{+why} Up.Deps{_ds, _ss, +es, _any, _sy, _tr, _asks, _bad}:
      _ea => eb => Eq.bit.absurd(&2, {Laws.moves(es, a, b) == True{} : Bool}, M2.mv.halt_clash(why, eb))

# LAW: and one behind another
law moves_miss:
  for f: Up.Fate
  for rest: Up.Deps
  for +a: String
  for +b: String
  for ih: walk.moves(rest, a, b)
  walk.moves(Up.deps.join(f, rest), a, b)

def moves_miss(f, rest, a, b, ih):
  match f rest:
    case Up.Became{_d, _o, _n, +edits, _m, _says, _trees} Up.Deps{_ds, _ss, +es, _any, _sy, _tr, _asks, _bad}:
      ea => eb => Equal.trans(Bool, Laws.moves(List.append(&2, U.Swap, edits, es), a, b),
        Bool.or(Laws.moves(edits, a, b), Laws.moves(es, a, b)), True{}, moves_append(edits, es, a, b),
        M2.mv.or_r(Laws.moves(edits, a, b), Laws.moves(es, a, b), ih(ea)(eb)))
    case Up.Waits{[]} Up.Deps{_ds, _ss, _es, _any, _sy, _tr, _asks, _bad}:
      ih
    case Up.Waits{+q <> +qs} Up.Deps{_ds, _ss, +es, _any, _sy, _tr, +asks, _bad}:
      ea => _eb => Eq.bit.absurd(&2, {Laws.moves(es, a, b) == True{} : Bool},
        Equal.cong(List<&2, Up.Ask>, Bool, xs => List.is_empty(&2, Up.Ask, xs),
          q <> List.append(&2, Up.Ask, qs, asks), [], ea))
    case Up.Halts{+why} Up.Deps{_ds, _ss, +es, _any, _sy, _tr, _asks, _bad}:
      _ea => eb => Eq.bit.absurd(&2, {Laws.moves(es, a, b) == True{} : Bool}, M2.mv.halt_clash(why, eb))

# LAW: a dependency left as it is moves nothing
law blank_stay:
  for says: List<&2, String>
  for +a: String
  for +b: String
  for h: fate.moves(Up.stay(M.Dep{"", "", "", M.Hub{""}}, says), a, b)
  {False{} == True{} : Bool}

def blank_stay(_says, _a, _b, h):
  h

# LAW: what a fate moves, an equal one does
law fate_as:
  for +f: Up.Fate
  for +g: Up.Fate
  for +a: String
  for +b: String
  for e: {f == g : Up.Fate}
  for h: fate.moves(f, a, b)
  fate.moves(g, a, b)

def fate_as(_f, _g, a, b, e, h):
  %e : fate.moves(_, a, b)
  h

# LAW: whichever way it is held
law blank_held:
  for +rs: List<&2, Up.Reply>
  for +only: String
  for +hub: String
  for +a: String
  for +b: String
  for h: fate.moves(Up.dep.hold(U.chosen(only, ""), rs, only, hub, M.Dep{"", "", "", M.Hub{""}}), a, b)
  Empty

def blank_held(rs, only, hub, a, b, h):
  +says = M5.blank.says(U.chosen(only, ""))
  Eq.bit.absurd(&1, Empty, blank_stay(says, a, b,
    fate_as(Up.dep.hold(U.chosen(only, ""), rs, only, hub, M.Dep{"", "", "", M.Hub{""}}),
      Up.stay(M.Dep{"", "", "", M.Hub{""}}, says), a, b, M5.blank_left(U.chosen(only, ""), rs, only, hub), h)))

# LAW: the blank pin a ledger answers for a name it does not have moves nothing
law blank_moves:
  for s: Bool
  for +rs: List<&2, Up.Reply>
  for +only: String
  for +hub: String
  for +a: String
  for +b: String
  for h: fate.moves(Up.dep.one(U.aim(s, M.Hub{""}), rs, only, hub, M.Dep{"", "", "", M.Hub{""}}), a, b)
  Empty

def blank_moves(s, rs, only, hub, a, b, h):
  match s:
    case True{}:
      blank_held(rs, only, hub, a, b, h)
    case False{}:
      blank_held(rs, only, hub, a, b, h)

# LAW: one dependency of the walk
law moves_step:
  for hit: Bool
  for +rs: List<&2, Up.Reply>
  for +only: String
  for +hub: String
  for +h: M.Dep
  for +t: List<&2, M.Dep>
  for +n: String
  for +a: String
  for +b: String
  for mv: fate.moves(Up.dep.one(U.aim(U.chosen(only, M.dep.name(M.find.pick(hit, h, M.find(t, n)))),
    M.source.dep(M.find.pick(hit, h, M.find(t, n)))), rs, only, hub, M.find.pick(hit, h, M.find(t, n))), a, b)
  for ih: fate.moves(Up.dep.one(U.aim(U.chosen(only, M.dep.name(M.find(t, n))), M.source.dep(M.find(t, n))), rs, only,
    hub, M.find(t, n)), a, b) -> walk.moves(Up.deps.walk(rs, only, hub, t), a, b)
  walk.moves(Up.deps.join(Up.dep.one(U.aim(U.chosen(only, M.dep.name(h)), M.source.dep(h)), rs, only, hub, h),
    Up.deps.walk(rs, only, hub, t)), a, b)

def moves_step(hit, rs, only, hub, h, t, _n, a, b, mv, ih):
  match hit:
    case True{}:
      moves_hit(Up.dep.one(U.aim(U.chosen(only, M.dep.name(h)), M.source.dep(h)), rs, only, hub, h),
        Up.deps.walk(rs, only, hub, t), a, b, mv)
    case False{}:
      moves_miss(Up.dep.one(U.aim(U.chosen(only, M.dep.name(h)), M.source.dep(h)), rs, only, hub, h),
        Up.deps.walk(rs, only, hub, t), a, b, ih(mv))

# LAW: the walk moves what the fate of the dependency a name finds moves
law moves_walk:
  for +rs: List<&2, Up.Reply>
  for +only: String
  for +hub: String
  for ds: List<&2, M.Dep>
  for +n: String
  for +a: String
  for +b: String
  for mv: fate.moves(Up.dep.one(U.aim(U.chosen(only, M.dep.name(M.find(ds, n))), M.source.dep(M.find(ds, n))), rs, only,
    hub, M.find(ds, n)), a, b)
  walk.moves(Up.deps.walk(rs, only, hub, ds), a, b)

def moves_walk(rs, only, hub, ds, n, a, b, mv):
  match ds:
    case []:
      Empty.absurd(walk.moves(Up.deps.walk(rs, only, hub, []), a, b), blank_moves(U.chosen(only, ""), rs, only, hub, a,
        b,
        mv))
    case +h <> +t:
      match h:
        case M.Dep{+hn, +hh, +he, +hs}:
          moves_step(String.eq(hn, n), rs, only, hub, M.Dep{hn, hh, he, hs}, t, n, a, b, mv,
            x => moves_walk(rs, only, hub, t, n, a, b, x))

# LAW: the moves of a finished upgrade are its dependency walk's
law done_moves:
  for old: M.Manifest
  for dd: Up.Deps
  for tt: Up.Tools
  for +ig: String
  for fs: List<&2, Up.Found>
  for +a: String
  for +b: String
  for ea: {M4.asks.of(dd) == [] : List<&2, Up.Ask>}
  for eb: {String.is_empty(M4.bad.of(dd)) == True{} : Bool}
  for h: walk.moves(dd, a, b)
  {Laws.moves(Up.next.swaps(Up.done(old, dd, tt, ig, fs)), a, b) == True{} : Bool}

def done_moves(old, dd, tt, _ig, _fs, _a, _b, ea, eb, h):
  match old dd tt:
    case M.Manifest{_n, _e, _i, _h, _pa, _pv, _ods, _ots} Up.Deps{_ds, _ss, _es, _dm, _dsy, _dtr, _da, _db}
      Up.Tools{_ts, _tm, _tsy, _ta, _tb}:
      h(ea)(eb)

# LAW: so are the upgrade's, when it does not stop
law moves_read:
  for r: M.Read
  for +only: String
  for +rs: List<&2, Up.Reply>
  for +n: String
  for +a: String
  for +b: String
  for good: {D1.ledger.good(r) == True{} : Bool}
  for mv: fate.moves(Up.dep.one(U.aim(U.chosen(only, M.dep.name(M.dep(r, n))), M.source.dep(M.dep(r, n))), rs, only,
    M.hub_of(r), M.dep(r, n)), a, b)
  for se: {String.is_empty(Up.next.stop(Up.next(only, r, rs))) == True{} : Bool}
  {Laws.moves(Up.next.swaps(Up.next(only, r, rs)), a, b) == True{} : Bool}

def moves_read(r, only, rs, n, a, b, good, mv, se):
  match r:
    case M.Bad{+why}:
      Eq.bit.absurd(&2, {Laws.moves(Up.next.swaps(Up.next(only, M.Bad{why}, rs)), a, b) == True{} : Bool}, good)
    case M.Good{m}:
      match m:
        case M.Manifest{+name, +entry, +bin, +hub, +pa, +pv, +ds, +ts}:
          M4.fin.known(nx => {Laws.moves(Up.next.swaps(nx), a, b) == True{} : Bool},
            Bool.or(U.known(only, ds), M.tool.known(only, ts)), only, rs, name, entry, bin, hub, pa, pv, ds, ts,
            ea => eb => ig => fs => _se => done_moves(M.Manifest{name, entry, bin, hub, pa, pv, ds, ts},
              Up.deps.walk(rs, only, M.hub.or(hub), ds),
              Up.tools.walk(rs, only, ts), ig, fs, a, b, ea, eb,
              moves_walk(rs, only, M.hub.or(hub), ds, n, a, b, mv)), se)

# LAW: moving to a version moves the lines that name the old one
law moves_version:
  for got: Up.Newer
  for +d: M.Dep
  for +was: String
  for +nv: String
  for +hash: String
  for t: M2.nt.at(got, nv, hash)
  fate.moves(Up.dep.newer(got, d, was), was, nv)

# LAW: the version's move, with or without the hash's before it
law swap_version:
  for none: Bool
  for +old: String
  for +hash: String
  for +was: String
  for +nv: String
  {Laws.moves(Up.swaps.put(none, old, hash, [U.Swap{was, nv}]), was, nv) == True{} : Bool}

def swap_version(none, old, hash, was, nv):
  match none:
    case True{}:
      %Equal.sym(Bool, String.eq(was, was), True{}, Eq.string_eq_self(was))
        : {Bool.or(Bool.and(_, String.eq(nv, nv)), False{}) == True{} : Bool}
      %Equal.sym(Bool, String.eq(nv, nv), True{}, Eq.string_eq_self(nv)) : {Bool.or(_, False{}) == True{} : Bool}
      {==}
    case False{}:
      %Equal.sym(Bool, String.eq(was, was), True{}, Eq.string_eq_self(was))
        : {Bool.or(Bool.and(String.eq(old, was), String.eq(hash, nv)), Bool.or(Bool.and(_, String.eq(nv, nv)), False{}))
          == True{} : Bool}
      %Equal.sym(Bool, String.eq(nv, nv), True{}, Eq.string_eq_self(nv))
        : {Bool.or(Bool.and(String.eq(old, was), String.eq(hash, nv)), Bool.or(_, False{})) == True{} : Bool}
      M2.mv.or_r(Bool.and(String.eq(old, was), String.eq(hash, nv)), True{}, {==})

def moves_version(got, d, was, nv, _hash, t):
  match got:
    case Up.Newest{}:
      Empty.absurd(fate.moves(Up.dep.newer(Up.Newest{}, d, was), was, nv), t)
    case Up.Newer{+v, +h, _entry}:
      match d:
        case M.Dep{_n, +old, _e, _s}:
          (ev, _eh) = t
          %Equal.sym(String, v, nv, ev)
            : {Laws.moves(Up.swaps.put(String.is_empty(old), old, h, [U.Swap{was, _}]), was, nv) == True{} : Bool}
          swap_version(String.is_empty(old), old, h, was, nv)
    case Up.NewAsk{_ask}:
      {==}
    case Up.NewNo{_why}:
      Unit{}

# LAW: and those that name its hash
law moves_hash:
  for got: Up.Newer
  for +d: M.Dep
  for +was: String
  for +nv: String
  for +hash: String
  for pinned: {String.is_empty(M.dep.hash(d)) == False{} : Bool}
  for t: M2.nt.at(got, nv, hash)
  fate.moves(Up.dep.newer(got, d, was), M.dep.hash(d), hash)

def moves_hash(got, d, was, _nv, hash, pinned, t):
  match got:
    case Up.Newest{}:
      Empty.absurd(fate.moves(Up.dep.newer(Up.Newest{}, d, was), M.dep.hash(d), hash), t)
    case Up.Newer{+v, +h, _entry}:
      match d:
        case M.Dep{_n, +old, _e, _s}:
          (_ev, eh) = t
          %Equal.sym(Bool, String.is_empty(old), False{}, pinned)
            : {Laws.moves(Up.swaps.put(_, old, h, [U.Swap{was, v}]), old, hash) == True{} : Bool}
          %Equal.sym(String, h, hash, eh)
            : {Bool.or(Bool.and(String.eq(old, old), String.eq(_, hash)), Laws.moves([U.Swap{was, v}], old, hash))
              == True{} : Bool}
          %Equal.sym(Bool, String.eq(old, old), True{}, Eq.string_eq_self(old))
            : {Bool.or(Bool.and(_, String.eq(hash, hash)), Laws.moves([U.Swap{was, v}], old, hash)) == True{} : Bool}
          %Equal.sym(Bool, String.eq(hash, hash), True{}, Eq.string_eq_self(hash))
            : {Bool.or(_, Laws.moves([U.Swap{was, v}], old, hash)) == True{} : Bool}
          {==}
    case Up.NewAsk{_ask}:
      {==}
    case Up.NewNo{_why}:
      Unit{}

# LAW: so does a dependency that is followed
law followed_moves_version:
  for +rs: List<&2, Up.Reply>
  for +only: String
  for +hub: String
  for +d: M.Dep
  for +text: String
  for +nv: String
  for +hash: String
  for fo: {Laws.followed(only, M.dep.name(d), M.source.dep(d)) == True{} : Bool}
  for said: {Up.text.said(rs, Up.HubName{hub, Named.hub.part(D1.hub.version(M.source.dep(d)))}) == Up.Said{text}
    : Up.Said}
  for newest: {New.latest(text) == New.Latest{nv, hash} : New.Latest}
  for other: {String.eq(nv, D1.hub.version(M.source.dep(d))) == False{} : Bool}
  fate.moves(Up.dep.one(U.aim(U.chosen(only, M.dep.name(d)), M.source.dep(d)), rs, only, hub, d),
    D1.hub.version(M.source.dep(d)), nv)

def followed_moves_version(rs, only, hub, d, text, nv, hash, fo, said, newest, other):
  fate_as(Up.dep.newer(Up.newer.named(Up.newer.ok(Named.hub.part(D1.hub.version(M.source.dep(d))), nv, hash), rs, hub,
    Named.hub.part(D1.hub.version(M.source.dep(d))), nv, hash), d, D1.hub.version(M.source.dep(d))),
    Up.dep.one(U.aim(U.chosen(only, M.dep.name(d)), M.source.dep(d)), rs, only, hub,
      d), D1.hub.version(M.source.dep(d)), nv,
    Equal.sym(Up.Fate, Up.dep.one(U.aim(U.chosen(only, M.dep.name(d)), M.source.dep(d)), rs, only, hub, d),
      Up.dep.newer(Up.newer.named(Up.newer.ok(Named.hub.part(D1.hub.version(M.source.dep(d))), nv, hash), rs, hub,
        Named.hub.part(D1.hub.version(M.source.dep(d))), nv, hash), d, D1.hub.version(M.source.dep(d))),
      followed_other(rs, only, hub, d, text, nv, hash, fo, said, newest, other)),
    moves_version(Up.newer.named(Up.newer.ok(Named.hub.part(D1.hub.version(M.source.dep(d))), nv, hash), rs, hub,
      Named.hub.part(D1.hub.version(M.source.dep(d))), nv, hash), d, D1.hub.version(M.source.dep(d)), nv, hash,
      M2.nt.named(Up.newer.ok(Named.hub.part(D1.hub.version(M.source.dep(d))), nv, hash), rs, hub,
        Named.hub.part(D1.hub.version(M.source.dep(d))), nv, hash)))

# LAW: so does a dependency that is followed
law followed_moves_hash:
  for +rs: List<&2, Up.Reply>
  for +only: String
  for +hub: String
  for +d: M.Dep
  for +text: String
  for +nv: String
  for +hash: String
  for fo: {Laws.followed(only, M.dep.name(d), M.source.dep(d)) == True{} : Bool}
  for said: {Up.text.said(rs, Up.HubName{hub, Named.hub.part(D1.hub.version(M.source.dep(d)))}) == Up.Said{text}
    : Up.Said}
  for newest: {New.latest(text) == New.Latest{nv, hash} : New.Latest}
  for other: {String.eq(nv, D1.hub.version(M.source.dep(d))) == False{} : Bool}
  for pinned: {String.is_empty(M.dep.hash(d)) == False{} : Bool}
  fate.moves(Up.dep.one(U.aim(U.chosen(only, M.dep.name(d)), M.source.dep(d)), rs, only, hub, d), M.dep.hash(d), hash)

def followed_moves_hash(rs, only, hub, d, text, nv, hash, fo, said, newest, other, pinned):
  fate_as(Up.dep.newer(Up.newer.named(Up.newer.ok(Named.hub.part(D1.hub.version(M.source.dep(d))), nv, hash), rs, hub,
    Named.hub.part(D1.hub.version(M.source.dep(d))), nv, hash), d, D1.hub.version(M.source.dep(d))),
    Up.dep.one(U.aim(U.chosen(only, M.dep.name(d)), M.source.dep(d)), rs, only, hub, d), M.dep.hash(d), hash,
    Equal.sym(Up.Fate, Up.dep.one(U.aim(U.chosen(only, M.dep.name(d)), M.source.dep(d)), rs, only, hub, d),
      Up.dep.newer(Up.newer.named(Up.newer.ok(Named.hub.part(D1.hub.version(M.source.dep(d))), nv, hash), rs, hub,
        Named.hub.part(D1.hub.version(M.source.dep(d))), nv, hash), d, D1.hub.version(M.source.dep(d))),
      followed_other(rs, only, hub, d, text, nv, hash, fo, said, newest, other)),
    moves_hash(Up.newer.named(Up.newer.ok(Named.hub.part(D1.hub.version(M.source.dep(d))), nv, hash), rs, hub,
      Named.hub.part(D1.hub.version(M.source.dep(d))), nv, hash), d, D1.hub.version(M.source.dep(d)), nv, hash, pinned,
      M2.nt.named(Up.newer.ok(Named.hub.part(D1.hub.version(M.source.dep(d))), nv, hash), rs, hub,
        Named.hub.part(D1.hub.version(M.source.dep(d))), nv, hash)))

def Laws.upgrade_hub_moves_version(w, n, text, nv, hash, up, fo, said, newest, other, ok):
  match w:
    case W.World{args, +ledger, +listing, +replies, +ups}:
      match args:
        case W.Args{u, +only, +here}:
          match u:
            case False{}:
              Eq.bit.absurd(&2, {Laws.moves(D2.swaps(W.World{W.Args{False{}, only, here}, ledger, listing, replies,
                ups}),
                D1.hub.version(M.source.dep(M.dep(W.parsed(ledger), n))), nv) == True{} : Bool}, up)
            case True{}:
              moves_read(W.parsed(ledger), only, ups, n, D1.hub.version(M.source.dep(M.dep(W.parsed(ledger), n))), nv,
                M5.mv.hub_good(W.parsed(ledger), n, fo_full(only, n, M.source.dep(M.dep(W.parsed(ledger), n)), fo)),
                followed_moves_version(ups, only, M.hub_of(W.parsed(ledger)), M.dep(W.parsed(ledger), n), text, nv,
                  hash,
                  followed_here(W.parsed(ledger), only, n, fo), said, newest, other),
                M3.mv.stop_empty(Up.next(only, W.parsed(ledger), ups), listing, replies, ok))

def Laws.upgrade_hub_moves_hash(w, n, text, nv, hash, up, fo, said, newest, other, pinned, ok):
  match w:
    case W.World{args, +ledger, +listing, +replies, +ups}:
      match args:
        case W.Args{u, +only, +here}:
          match u:
            case False{}:
              Eq.bit.absurd(&2, {Laws.moves(D2.swaps(W.World{W.Args{False{}, only, here}, ledger, listing, replies,
                ups}),
                M.dep.hash(M.dep(W.parsed(ledger), n)), hash) == True{} : Bool}, up)
            case True{}:
              moves_read(W.parsed(ledger), only, ups, n, M.dep.hash(M.dep(W.parsed(ledger), n)), hash,
                M5.mv.hub_good(W.parsed(ledger), n, fo_full(only, n, M.source.dep(M.dep(W.parsed(ledger), n)), fo)),
                followed_moves_hash(ups, only, M.hub_of(W.parsed(ledger)), M.dep(W.parsed(ledger), n), text, nv, hash,
                  followed_here(W.parsed(ledger), only, n, fo), said, newest, other, pinned),
                M3.mv.stop_empty(Up.next(only, W.parsed(ledger), ups), listing, replies, ok))

# ---------------------------------------------------------------------------
# nothing is left at a version its import lines stop naming

# LAW: neither is not either
law not_or:
  for a: Bool
  for +b: Bool
  {Bool.and(Bool.not(a), Bool.not(b)) == Bool.not(Bool.or(a, b)) : Bool}

def not_or(a, _b):
  match a:
    case True{}:
      {==}
    case False{}:
      {==}

# LAW: no move has this as its old name, unless the lines stop naming it
law leaves_miss:
  for es: List<&2, U.Swap>
  for +nv: String
  {D2.olds.miss(es, nv) == Bool.not(Up.leaves(es, nv)) : Bool}

def leaves_miss(es, nv):
  match es:
    case []:
      {==}
    case U.Swap{+o, _n} <> +t:
      Equal.trans(Bool, Bool.and(Bool.not(String.eq(o, nv)), D2.olds.miss(t, nv)),
        Bool.and(Bool.not(String.eq(o, nv)), Bool.not(Up.leaves(t, nv))),
        Bool.not(Bool.or(String.eq(o, nv), Up.leaves(t, nv))),
        Equal.cong(Bool, Bool, x => Bool.and(Bool.not(String.eq(o, nv)), x), D2.olds.miss(t, nv),
          Bool.not(Up.leaves(t, nv)), leaves_miss(t, nv)), not_or(String.eq(o, nv), Up.leaves(t, nv)))

# LAW: a dependency at a hub version is at that version
law hub_nv:
  for src: M.Source
  for ne: {String.is_empty(D1.hub.version(src)) == False{} : Bool}
  {M.source.nv(src) == D1.hub.version(src) : String}

def hub_nv(src, ne):
  match src:
    case M.Hub{_nv}:
      {==}
    case M.Git{+url, +rev, +tag, +root, +nar, +vend}:
      Eq.bit.absurd2(&2, {M.source.nv(M.Git{url, rev, tag, root, nar, vend}) == "" : String}, ne)
    case M.Member{+path, +nv}:
      Eq.bit.absurd2(&2, {M.source.nv(M.Member{path, nv}) == "" : String}, ne)

# LAW: no reason to refuse means this one is not stranded
law pick_here:
  for c: Bool
  for +name: String
  for +nv: String
  for +rest: String
  for no: {String.is_empty(Up.stranded.or(c, name, nv, _u => rest)) == True{} : Bool}
  {c == False{} : Bool}

def pick_here(c, _name, _nv, _rest, no):
  match c:
    case True{}:
      Eq.bit.absurd(&2, {True{} == False{} : Bool}, no)
    case False{}:
      {==}

# LAW: and none behind it is
law pick_rest:
  for c: Bool
  for +name: String
  for +nv: String
  for +rest: String
  for no: {String.is_empty(Up.stranded.or(c, name, nv, _u => rest)) == True{} : Bool}
  {String.is_empty(rest) == True{} : Bool}

def pick_rest(c, _name, _nv, rest, no):
  match c:
    case True{}:
      Eq.bit.absurd(&2, {String.is_empty(rest) == True{} : Bool}, no)
    case False{}:
      no

# LAW: a version that is one, and is not stranded, is still named
law still_named:
  for none: Bool
  for +left: Bool
  for ne: {none == False{} : Bool}
  for no: {Bool.and(Bool.not(none), left) == False{} : Bool}
  {left == False{} : Bool}

def still_named(none, left, ne, no):
  match none:
    case True{}:
      Eq.bit.absurd2(&2, {left == False{} : Bool}, ne)
    case False{}:
      no

# LAW: with whether the first entry is the one looked for decided
law stranded_step:
  for hit: Bool
  for +name: String
  for +hash: String
  for +entry: String
  for +src: M.Source
  for +t: List<&2, M.Dep>
  for +es: List<&2, U.Swap>
  for +n: String
  for +no: {String.is_empty(Up.stranded(M.Dep{name, hash, entry, src} <> t, es)) == True{} : Bool}
  for +ne: {String.is_empty(D1.hub.version(M.source.dep(M.find.pick(hit, M.Dep{name, hash, entry, src}, M.find(t, n)))))
    == False{} : Bool}
  for ih: {String.is_empty(Up.stranded(t, es)) == True{} : Bool} ->
    {String.is_empty(D1.hub.version(M.source.dep(M.find(t, n)))) == False{} : Bool} ->
    {Up.leaves(es, D1.hub.version(M.source.dep(M.find(t, n)))) == False{} : Bool}
  {Up.leaves(es, D1.hub.version(M.source.dep(M.find.pick(hit, M.Dep{name, hash, entry, src}, M.find(t, n)))))
    == False{} : Bool}

def stranded_step(hit, name, _hash, _entry, src, t, es, _n, no, ne, ih):
  match hit:
    case True{}:
      %hub_nv(src, ne) : {Up.leaves(es, _) == False{} : Bool}
      still_named(String.is_empty(M.source.nv(src)), Up.leaves(es, M.source.nv(src)),
        Equal.trans(Bool, String.is_empty(M.source.nv(src)), String.is_empty(D1.hub.version(src)), False{},
          Equal.cong(String, Bool, x => String.is_empty(x), M.source.nv(src), D1.hub.version(src),
            hub_nv(src, ne)), ne),
        pick_here(Bool.and(Bool.not(String.is_empty(M.source.nv(src))), Up.leaves(es, M.source.nv(src))), name,
          M.source.nv(src), Up.stranded(t, es), no))
    case False{}:
      ih(pick_rest(Bool.and(Bool.not(String.is_empty(M.source.nv(src))), Up.leaves(es, M.source.nv(src))), name,
        M.source.nv(src), Up.stranded(t, es), no))(ne)

# LAW: when no entry is refused, the lines still name the version of each
law stranded_none:
  for ds: List<&2, M.Dep>
  for +es: List<&2, U.Swap>
  for +n: String
  for no: {String.is_empty(Up.stranded(ds, es)) == True{} : Bool}
  for ne: {String.is_empty(D1.hub.version(M.source.dep(M.find(ds, n)))) == False{} : Bool}
  {Up.leaves(es, D1.hub.version(M.source.dep(M.find(ds, n)))) == False{} : Bool}

def stranded_none(ds, es, n, no, ne):
  match ds:
    case []:
      Eq.bit.absurd2(&2, {Up.leaves(es, "") == False{} : Bool}, ne)
    case h <> +t:
      match h:
        case M.Dep{+name, +hash, +entry, +src}:
          stranded_step(String.eq(name, n), name, hash, entry, src, t, es, n, no, ne,
            a => b => stranded_none(t, es, n, a, b))

# LAW: an upgrade that fits its ledger strands nothing
law fit_left:
  for ok: Bool
  for +left: String
  for no: {String.is_empty(Bool.pick(String, ok, left, Rend.unrenderable())) == True{} : Bool}
  {String.is_empty(left) == True{} : Bool}

def fit_left(ok, left, no):
  match ok:
    case True{}:
      no
    case False{}:
      Eq.bit.absurd(&2, {String.is_empty(left) == True{} : Bool}, no)

# what a finished upgrade that moved something leaves named
def none.behind(nx: Up.Next, +n: String) -> Type:
  Up.Next{+model, moved, _stop, _asks, _trees, _vends, _says, _edits, _found, _drops, +swaps} = nx
  {moved == True{} : Bool} -> {String.is_empty(D1.hub.version(M.source.dep(M.dep(model, n)))) == False{} : Bool} ->
    {D2.olds.miss(swaps, D1.hub.version(M.source.dep(M.dep(model, n)))) == True{} : Bool}

# LAW: over the dependencies and the moves it is done with
law behind_moved:
  for +next: M.Manifest
  for +ds: List<&2, M.Dep>
  for +es: List<&2, U.Swap>
  for +n: String
  for se: {String.is_empty(Up.fit.why(True{}, next, Up.stranded(ds, es))) == True{} : Bool}
  for ne: {String.is_empty(D1.hub.version(M.source.dep(M.find(ds, n)))) == False{} : Bool}
  {D2.olds.miss(es, D1.hub.version(M.source.dep(M.find(ds, n)))) == True{} : Bool}

def behind_moved(next, ds, es, n, se, ne):
  Equal.trans(Bool, D2.olds.miss(es, D1.hub.version(M.source.dep(M.find(ds, n)))),
    Bool.not(Up.leaves(es, D1.hub.version(M.source.dep(M.find(ds, n))))), True{},
    leaves_miss(es, D1.hub.version(M.source.dep(M.find(ds, n)))),
    Equal.cong(Bool, Bool, x => Bool.not(x), Up.leaves(es, D1.hub.version(M.source.dep(M.find(ds, n)))), False{},
      stranded_none(ds, es, n, fit_left(Rend.renderable(next), Up.stranded(ds, es), se), ne)))

# LAW: so nothing is left behind by an upgrade that is done
law done_behind:
  for old: M.Manifest
  for dd: Up.Deps
  for tt: Up.Tools
  for +ig: String
  for fs: List<&2, Up.Found>
  for +n: String
  for se: {String.is_empty(Up.next.stop(Up.done(old, dd, tt, ig, fs))) == True{} : Bool}
  none.behind(Up.done(old, dd, tt, ig, fs), n)

def done_behind(old, dd, tt, _ig, _fs, n, se):
  match old dd tt:
    case M.Manifest{+name, +entry, +bin, +hub, +pa, +pv, _ods, _ots} Up.Deps{+ds, _ss, +es, True{}, _dsy, _dtr, _da,
      _db}
      Up.Tools{+ts, _tm, _tsy, _ta, _tb}:
      _mv => ne => behind_moved(M.Manifest{name, entry, bin, hub, pa, pv, ds, ts}, ds, es, n, se, ne)
    case M.Manifest{+name, +entry, +bin, +hub, +pa, +pv, _ods, _ots} Up.Deps{+ds, _ss, +es, False{}, _dsy, _dtr, _da,
      _db}
      Up.Tools{+ts, True{}, _tsy, _ta, _tb}:
      _mv => ne => behind_moved(M.Manifest{name, entry, bin, hub, pa, pv, ds, ts}, ds, es, n, se, ne)
    case M.Manifest{+name, +entry, +bin, +hub, +pa, +pv, +ods, +ots} Up.Deps{+ds, _ss, +es, False{}, _dsy, _dtr, _da,
      _db}
      Up.Tools{+ts, False{}, _tsy, _ta, _tb}:
      mv => _ne => Eq.bit.absurd(&2, {D2.olds.miss(es, D1.hub.version(M.source.dep(M.find(ods, n)))) == True{} : Bool},
        mv)

# LAW: nor by one that does not stop
law behind_read:
  for r: M.Read
  for +only: String
  for +rs: List<&2, Up.Reply>
  for +n: String
  for se: {String.is_empty(Up.next.stop(Up.next(only, r, rs))) == True{} : Bool}
  none.behind(Up.next(only, r, rs), n)

def behind_read(r, only, rs, n, se):
  match r:
    case M.Bad{+why}:
      mv => _ne => Eq.bit.absurd(&2, {D2.olds.miss([], "") == True{} : Bool}, mv)
    case M.Good{m}:
      match m:
        case M.Manifest{+name, +entry, +bin, +hub, +pa, +pv, +ds, +ts}:
          M4.fin.known(nx => none.behind(nx, n), Bool.or(U.known(only, ds), M.tool.known(only, ts)), only, rs, name,
            entry,
            bin, hub, pa, pv, ds, ts,
            _ea => _eb => ig => fs => sd => done_behind(M.Manifest{name, entry, bin, hub, pa, pv, ds, ts},
              Up.deps.walk(rs, only, M.hub.or(hub), ds),
              Up.tools.walk(rs, only, ts), ig, fs, n, sd), se)

# LAW: what holds of the parts of an upgrade holds of it
law behind_open:
  for nx: Up.Next
  for +n: String
  for h: none.behind(nx, n)
  for mv: {Up.next.moved(nx) == True{} : Bool}
  for ne: {String.is_empty(D1.hub.version(M.source.dep(M.dep(Up.next.model(nx), n)))) == False{} : Bool}
  {D2.olds.miss(Up.next.swaps(nx), D1.hub.version(M.source.dep(M.dep(Up.next.model(nx), n)))) == True{} : Bool}

def behind_open(nx, _n, h, mv, ne):
  match nx:
    case Up.Next{_model, _moved, _stop, _asks, _trees, _vends, _says, _edits, _found, _drops, _swaps}:
      h(mv)(ne)

def Laws.upgrade_leaves_none_behind(w, n, up, moved, ok, named):
  match w:
    case W.World{args, +ledger, +listing, +replies, +ups}:
      match args:
        case W.Args{u, +only, +here}:
          match u:
            case False{}:
              +w0 : W.World = W.World{W.Args{False{}, only, here}, ledger, listing, replies, ups}
              Eq.bit.absurd(&2, {D2.olds.miss(D2.swaps(w0),
                D1.hub.version(M.source.dep(M.dep(P.ledger.next(w0), n)))) == True{} : Bool}, up)
            case True{}:
              +nx = Up.next(only, W.parsed(ledger), ups)
              behind_open(nx, n, behind_read(W.parsed(ledger), only, ups, n,
                M3.mv.stop_empty(nx, listing, replies, ok)), moved, named)

# ---------------------------------------------------------------------------
# a tool a hub name pins is left where it is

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
        Only.tjoin_skip(pin, Up.tools.walk(rs, only, t), tn, m,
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
