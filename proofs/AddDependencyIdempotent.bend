# proofs of laws/AddDependencyIdempotent.bend
import Base
import ../src/check/eq.bend as Eq
import ../src/ledger/manifest.bend as M
import ../src/ledger/render.bend as Rend
import ../src/add/world.bend as A
import ../laws/AddDependencyIdempotent.bend as Laws
import ../laws/LedgerAddIdempotent.bend as L1
import ./lemmas/AddPlanEffects.bend as M1
import ./lemmas/LockPlannerFacts.bend as M2
import ./lemmas/PutFacts.bend as PF

# LAW: keeping the bit a kept source already carries changes nothing. A
# vendored git source says it is vendored, and vendoring it again is itself;
# a hub source is never vendored.
law revend_again:
  for k: Bool
  for s: M.Source
  {Rend.revend(M.source.vendor(Rend.revend(k, s)), s) == Rend.revend(k, s) : M.Source}

def revend_again(k, s):
  match k:
    case True{}:
      match s:
        case M.Hub{_named}:
          {==}
        case M.Git{url, rev, tag, root, nar, vend}:
          {==}
        case M.Member{_path, _named}:
          {==}
    case False{}:
      match s:
        case M.Hub{_named}:
          {==}
        case M.Member{_path, _named}:
          {==}
        case M.Git{url, rev, tag, root, nar, vend}:
          match vend:
            case True{}:
              {==}
            case False{}:
              {==}

# LAW: a dependency added again to the list the first add made is the one the
# first add wrote: the lookup finds that entry, and its bit is kept as it is
law readd_again:
  for +ds: List<&2, M.Dep>
  for +d: M.Dep
  {Rend.readd(Rend.put(ds, Rend.readd(ds, d)), d) == Rend.readd(ds, d) : M.Dep}

def readd_again(ds, d):
  match d:
    case M.Dep{+n, h, e, s}:
      +kept : M.Source = Rend.revend(M.source.vendor(M.source.dep(M.find(ds, n))), s)
      Equal.cong(M.Source, M.Dep, y => M.Dep{n, h, e, y},
        Rend.revend(M.source.vendor(M.source.dep(M.find(Rend.put(ds, M.Dep{n, h, e, kept}), n))), s),
        kept,
        Equal.trans(M.Source,
          Rend.revend(M.source.vendor(M.source.dep(M.find(Rend.put(ds, M.Dep{n, h, e, kept}), n))), s),
          Rend.revend(M.source.vendor(kept), s),
          kept,
          Equal.cong(M.Dep, M.Source, y => Rend.revend(M.source.vendor(M.source.dep(y)), s),
            M.find(Rend.put(ds, M.Dep{n, h, e, kept}), n), M.Dep{n, h, e, kept}, PF.put_find(ds, n, h, e, kept)),
          revend_again(M.source.vendor(M.source.dep(M.find(ds, n))), s)))

# Adding again with the kept bit is adding the dependency the first add wrote,
# by `readd_again`, and adding that twice is adding it once, by `add_idem`.
def Laws.add_keep_idem(m, d):
  match m:
    case M.Manifest{+n, +e, +b, +hb, +hbpa, +hbpv, +ds, +ts}:
      Equal.trans(M.Manifest,
        Rend.add(Rend.add(M.Manifest{n, e, b, hb, hbpa, hbpv, ds, ts}, Rend.readd(ds, d)),
          Rend.readd(Rend.put(ds, Rend.readd(ds, d)), d)),
        Rend.add(Rend.add(M.Manifest{n, e, b, hb, hbpa, hbpv, ds, ts}, Rend.readd(ds, d)),
          Rend.readd(ds, d)),
        Rend.add(M.Manifest{n, e, b, hb, hbpa, hbpv, ds, ts}, Rend.readd(ds, d)),
        Equal.cong(M.Dep, M.Manifest,
          y => Rend.add(Rend.add(M.Manifest{n, e, b, hb, hbpa, hbpv, ds, ts}, Rend.readd(ds, d)), y),
          Rend.readd(Rend.put(ds, Rend.readd(ds, d)), d),
          Rend.readd(ds, d),
          readd_again(ds, d)),
        L1.add_idem(M.Manifest{n, e, b, hb, hbpa, hbpv, ds, ts}, Rend.readd(ds, d)))
