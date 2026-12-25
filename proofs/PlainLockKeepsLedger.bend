# proofs of laws/PlainLockKeepsLedger.bend
import Base
import ../src/check/eq.bend as Eq
import ../src/lock/plan.bend as P
import ../src/ledger/manifest.bend as M
import ../src/lock/lock.bend as L
import ../src/lock/world.bend as W
import ../src/lock/up.bend as Up
import ../src/add/world.bend as A
import ../laws/PlainLockKeepsLedger.bend as Laws
import ../laws/WalkPinsLedgerSources.bend as L1
import ../laws/defs/LockInputs.bend as D1
import ./lemmas/LockPlannerFacts.bend as M1
import ./lemmas/PlanEffectFacts.bend as M2
import ./lemmas/PlainLockShape.bend as M3

# LAW: and a plain lock leaves nothing at ez.toml, whatever was decided
law made_keeps_ledger:
  for +nx: Up.Next
  for +cs: List<&2, String>
  for +js: List<&2, W.Judged>
  for d: P.Doc
  {P.put.plan(P.made(M3.bare(nx), cs, js, d), "ez.toml") == P.Kept{} : P.Wrote}

def made_keeps_ledger(nx, cs, js, d):
  match d:
    case P.Doc{+text}:
      +lay = P.lays(cs, [], js, P.names.lay(L.names.read(text), [P.Write{P.lockfile(), text}]))
      Equal.trans(P.Wrote, P.put.in(P.says.of(Up.next.says(nx), lay), "ez.toml"), P.put.in(lay, "ez.toml"),
        P.Kept{}, M2.says_put(Up.next.says(nx), lay, "ez.toml"),
        M2.lays_names_put(cs, [], js, L.names.read(text), [P.Write{P.lockfile(), text}], "ez.toml"))
    case P.Stop{_why}:
      {==}

# A plain lock's World is one whose args say no `--upgrade`; the other arm
# contradicts the premise.
def Laws.plain_lock_keeps_ledger(w, e):
  match w:
    case W.World{args, +ledger, listing, +replies, +ups}:
      match args:
        case W.Args{up, only, here}:
          match up:
            case True{}:
              Eq.bit.absurd2(&2, {P.put(W.World{W.Args{True{}, only, here}, ledger, listing,
                replies, ups}, "ez.toml") == P.Kept{} : P.Wrote}, e)
            case False{}:
              +nx = W.next.plain(ledger, ups)
              +cs = P.cloned(W.replies.of(nx, replies))
              +js = W.judged.of(nx, replies)
              +dc = P.decide(W.inputs.of(nx, listing, replies))
              %M3.plain_bare(ledger, ups) : {P.put.plan(P.made(_, cs, js, dc), "ez.toml") == P.Kept{} : P.Wrote}
              made_keeps_ledger(nx, cs, js, dc)

def Laws.plain_lock_pins_ledger_sources(w, e):
  match w:
    case W.World{args, +ledger, listing, +replies, +ups}:
      match args:
        case W.Args{up, only, here}:
          match up:
            case True{}:
              Eq.bit.absurd2(&2,
                  {D1.pinned.all(D1.origins(W.World{W.Args{True{}, only, here}, ledger, listing, replies, ups}),
                P.packs(W.World{W.Args{True{}, only, here}, ledger, listing, replies, ups}))
                == P.packs(W.World{W.Args{True{}, only, here}, ledger, listing, replies, ups})
                : List<&2, L.Pack>}, e)
            case False{}:
              match listing:
                case W.Unlisted{+why}:
                  %M3.plain_bare(ledger,
                      ups) : {D1.pinned.all(W.next.origins(_), P.packs.of(_, W.Unlisted{why}, replies))
                    == P.packs.of(_, W.Unlisted{why}, replies) : List<&2, L.Pack>}
                  {==}
                case W.Listed{+fs}:
                  +nx = W.next.plain(ledger, ups)
                  +js = W.judged.of(nx, replies)
                  +ns = P.table(Up.next.model(nx), js)
                  +rs = List.append(&2, String, P.roots(fs), L.name.hashes(ns, P.roots.named(fs)))
                  %M3.plain_bare(ledger, ups) : {D1.pinned.all(W.next.origins(_), P.packs.of(_, W.Listed{fs}, replies))
                    == P.packs.of(_, W.Listed{fs}, replies) : List<&2, L.Pack>}
                  L1.walk_pins_ledger_sources(P.walk.fuel(rs, ns, js), W.next.origins(nx), ns, js,
                    P.Walk{rs, [], [], ""}, {==})
