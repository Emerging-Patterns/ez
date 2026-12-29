# a lock that was made resolved every name it needs: the names its sources
# import, its hub tools are pinned by, and its packages import
import Base
import ../../src/check/eq.bend as Eq
import ../../src/check/str.bend as Str
import ../../src/pkg/pkg.bend as K
import ../../src/ledger/manifest.bend as M
import ../../src/lock/lock.bend as L
import ../../src/lock/world.bend as W
import ../../src/lock/plan.bend as P
import ./WalkReach.bend as R
import ./MadeLockFacts.bend as Made

# every name a lock over these packages needs. Proof vocabulary.
def need(+led: M.Read, +js: List<&2, W.Judged>, listing: W.Listing, ps: List<&2, L.Pack>) -> List<&2, String>:
  List.append(&2, String, P.roots.named(P.listing.files(listing)), P.named.far(led, js, ps))

# ---------------------------------------------------------------------------
# no name a lock needs is empty, which is what a search that found nothing
# answers

# whether no name of a list is empty. Proof vocabulary.
def full(nvs: List<&2, String>) -> Bool:
  match nvs:
    case []:
      True{}
    case h <> t:
      Bool.and(Bool.not(String.is_empty(h)), full(t))

law full_append:
  for xs: List<&2, String>
  for +ys: List<&2, String>
  for ex: {full(xs) == True{} : Bool}
  for ey: {full(ys) == True{} : Bool}
  {full(List.append(&2, String, xs, ys)) == True{} : Bool}

def full_append(xs, ys, ex, ey):
  match xs:
    case []:
      ey
    case +h <> +t:
      +one = Bool.not(String.is_empty(h))
      +e = ex
      Str.and_true(one, full(List.append(&2, String, t, ys)), Eq.and.left(one, full(t), e),
        full_append(t, ys, Eq.and.right(one, full(t), e), ey))

# LAW: a name kept only when it is not empty is not empty
law full_put:
  for b: Bool
  for +nv: String
  for e: {String.is_empty(nv) == b : Bool}
  {full(Bool.pick(List<&2, String>, b, [], [nv])) == True{} : Bool}

def full_put(b, nv, e):
  match b:
    case True{}:
      {==}
    case False{}:
      %Equal.sym(Bool, String.is_empty(nv), False{}, e) : {Bool.and(Bool.not(_), True{}) == True{} : Bool}
      {==}

law full_named:
  for ms: List<&2, String>
  {full(L.named(ms)) == True{} : Bool}

def full_named(ms):
  match ms:
    case []:
      {==}
    case +h <> +t:
      full_append(L.named.put(h), L.named(t), full_put(String.is_empty(K.named.of(h)), K.named.of(h), {==}),
        full_named(t))

law full_pick:
  for b: Bool
  for +xs: List<&2, String>
  for e: {full(xs) == True{} : Bool}
  {full(Bool.pick(List<&2, String>, b, [], xs)) == True{} : Bool}

def full_pick(b, _xs, e):
  match b:
    case True{}:
      {==}
    case False{}:
      e

law full_roots:
  for fs: List<&2, W.Source>
  {full(P.roots.named(fs)) == True{} : Bool}

def full_roots(fs):
  match fs:
    case []:
      {==}
    case W.Source{+at, +text} <> +t:
      full_append(P.roots.named.one(W.Source{at, text}), P.roots.named(t),
        full_pick(String.starts_with(at, ".ez/"), L.named(K.header(text)), full_named(K.header(text))),
        full_roots(t))

law full_hubs:
  for ts: List<&2, M.Cli>
  {full(L.tool.hubs(ts)) == True{} : Bool}

def full_hubs(ts):
  match ts:
    case []:
      {==}
    case M.Cli{+n, +e, +b, +src} <> +t:
      full_append(L.tool.hub(M.Cli{n, e, b, src}), L.tool.hubs(t),
        full_put(String.is_empty(M.source.nv(src)), M.source.nv(src), {==}), full_hubs(t))

law full_packs:
  for +js: List<&2, W.Judged>
  for ps: List<&2, L.Pack>
  {full(P.packs.named(js, ps)) == True{} : Bool}

def full_packs(js, ps):
  match ps:
    case []:
      {==}
    case +h <> +t:
      +ms = L.imports(P.pack.srcs(P.look(js, L.pack.hash(h))))
      full_append(L.named(ms), P.packs.named(js, t), full_named(ms), full_packs(js, t))

law full_need:
  for +led: M.Read
  for +js: List<&2, W.Judged>
  for +listing: W.Listing
  for +ps: List<&2, L.Pack>
  {full(need(led, js, listing, ps)) == True{} : Bool}

def full_need(led, js, listing, ps):
  full_append(P.roots.named(P.listing.files(listing)), P.named.far(led, js, ps),
    full_roots(P.listing.files(listing)),
    full_append(L.ledger.tools(led), P.packs.named(js, ps), full_hubs(M.tools_of(led)), full_packs(js, ps)))

# ---------------------------------------------------------------------------
# a search that found no unresolved name

# LAW: a search of names that are not empty finds nothing only when its head
# is resolved
law head_known:
  for gone: Bool
  for +nv: String
  for +rest: String
  for n: {Bool.not(String.is_empty(nv)) == True{} : Bool}
  for e: {String.is_empty(P.names.missing.pick(gone, nv, _u => rest)) == True{} : Bool}
  {Bool.not(gone) == True{} : Bool}

def head_known(gone, nv, _rest, n, e):
  match gone:
    case False{}:
      {==}
    case True{}:
      %e : {Bool.not(_) == True{} : Bool}
      n

# LAW: and nothing in its tail
law tail_known:
  for gone: Bool
  for +nv: String
  for +rest: String
  for n: {Bool.not(String.is_empty(nv)) == True{} : Bool}
  for e: {String.is_empty(P.names.missing.pick(gone, nv, _u => rest)) == True{} : Bool}
  {String.is_empty(rest) == True{} : Bool}

def tail_known(gone, nv, rest, n, e):
  match gone:
    case False{}:
      e
    case True{}:
      Eq.bit.absurd(&2, {String.is_empty(rest) == True{} : Bool},
        Equal.trans(Bool, False{}, String.is_empty(nv), True{},
          Equal.sym(Bool, String.is_empty(nv), False{}, Eq.not.true(String.is_empty(nv), n)), e))

# LAW: when no name of a list is missing, the table gives each one a hash
law none_missing:
  for nvs: List<&2, String>
  for +ns: List<&2, L.Name>
  for +nv: String
  for +f: {full(nvs) == True{} : Bool}
  for +e: {String.is_empty(P.names.missing(ns, nvs)) == True{} : Bool}
  for h: {L.seen.holds(nvs, nv) == True{} : Bool}
  {Bool.not(String.is_empty(L.name.find(ns, nv))) == True{} : Bool}

def none_missing(nvs, ns, nv, f, e, h):
  match nvs:
    case []:
      Eq.bit.absurd(&2, {Bool.not(String.is_empty(L.name.find(ns, nv))) == True{} : Bool}, h)
    case +x <> +t:
      +one = Bool.not(String.is_empty(x))
      +gone = String.is_empty(L.name.find(ns, x))
      +n = Eq.and.left(one, full(t), f)
      R.any_both(String.eq(x, nv), L.seen.holds(t, nv), Bool.not(String.is_empty(L.name.find(ns, nv))),
        a => (%Str.string_eq_true(x, nv, a) : {Bool.not(String.is_empty(L.name.find(ns, _))) == True{} : Bool}
          head_known(gone, x, P.names.missing(ns, t), n, e)),
        b => none_missing(t, ns, nv, Eq.and.right(one, full(t), f),
          tail_known(gone, x, P.names.missing(ns, t), n, e), b), h)

# ---------------------------------------------------------------------------
# a name nothing resolved stops the lock

# LAW: nothing wrong is nothing wrong with what was looked at first
law then_first:
  for first: String
  for +last: String
  for e: {String.is_empty(P.why.then(first, _u => last)) == True{} : Bool}
  {String.is_empty(first) == True{} : Bool}

def then_first(first, last, e):
  match first:
    case SNil{}:
      {==}
    case SCon{+c, +cs}:
      e

# LAW: a refusal always has words
law refused_said:
  for +what: String
  for why: String
  {String.is_empty(P.refused.why(what, why)) == False{} : Bool}

def refused_said(what, why):
  match why:
    case SNil{}:
      {==}
    case SCon{+c, +cs}:
      {==}

law open_said:
  for found: P.Look
  for +nv: String
  {String.is_empty(P.names.open.why(found, nv)) == False{} : Bool}

def open_said(found, nv):
  match found:
    case P.Absent{}:
      {==}
    case P.Found{v}:
      match v:
        case W.No{+why}:
          refused_said(nv, why)
        case W.Ok{_fs, _ss}:
          {==}
        case W.Named{_names}:
          {==}

# LAW: a fault that has words is none only when there is no fault
law missing_none:
  for none: Bool
  for +reason: String
  for said: {String.is_empty(reason) == False{} : Bool}
  for e: {String.is_empty(P.why.missing.at(none, _u => reason)) == True{} : Bool}
  {none == True{} : Bool}

def missing_none(none, reason, said, e):
  match none:
    case True{}:
      {==}
    case False{}:
      Equal.trans(Bool, False{}, String.is_empty(reason), True{},
        Equal.sym(Bool, String.is_empty(reason), False{}, said), e)

# LAW: names that do not stop the lock are all resolved
law why_resolved:
  for +lns: List<&2, L.Name>
  for +ns: List<&2, L.Name>
  for +js: List<&2, W.Judged>
  for +roots: List<&2, String>
  for +nvs: List<&2, String>
  for e: {String.is_empty(P.names.why(lns, ns, js, roots, nvs)) == True{} : Bool}
  {String.is_empty(P.names.missing(ns, nvs)) == True{} : Bool}

def why_resolved(lns, ns, js, roots, nvs, e):
  +bad = P.names.ruled(nvs)
  +far = P.names.missing(lns, roots)
  +gone = P.names.missing(ns, nvs)
  +said = P.names.open.why(P.look(js, gone), gone)
  +third = P.why.missing(gone, _u => said)
  +second = P.why.missing(far, _u => P.names.unledgered.why(far, lns))
  missing_none(String.is_empty(gone), said, open_said(P.look(js, gone), gone),
    Made.then_last(second, third,
      Made.then_last(P.why.missing(bad, _u => K.unnamed.why(bad)), P.why.then(second, _u => third), e)))

# ---------------------------------------------------------------------------
# so a lock that was made resolved them

# whether every name a lock of this walk needs is resolved. Proof vocabulary.
def resolved(+led: M.Read, +js: List<&2, W.Judged>, listing: W.Listing, ps: List<&2, L.Pack>) -> Bool:
  String.is_empty(P.names.missing(P.table(led, js), need(led, js, listing, ps)))

law bad_resolved:
  for +text: String
  for clean: Bool
  for +bad: String
  for +asks: List<&2, String>
  for +led: M.Read
  for +listing: W.Listing
  for +js: List<&2, W.Judged>
  for +ps: List<&2, L.Pack>
  for e: {P.Doc{text} == P.doc.bad(clean, bad, asks, led, listing, P.table(led, js), js, ps) : P.Doc}
  {resolved(led, js, listing, ps) == True{} : Bool}

def bad_resolved(text, clean, bad, asks, led, listing, js, ps, e):
  match clean:
    case False{}:
      Made.stopped(text, bad, resolved(led, js, listing, ps), e)
    case True{}:
      +ns = P.table(led, js)
      +roots = P.roots.named(P.listing.files(listing))
      +nvs = need(led, js, listing, ps)
      +rs = P.reaches(ns, js, L.ledger.tools(led))
      +first = P.names.why(L.ledger.names(led), ns, js, roots, nvs)
      +why = P.why.then(first, _u => P.reaches.why(rs))
      why_resolved(L.ledger.names(led), ns, js, roots, nvs,
        then_first(first, P.reaches.why(rs),
          Eq.and.left(String.is_empty(why), List.is_empty(&2, String, asks),
            Made.named_none(text, String.is_empty(why), why, asks, ns, nvs, P.closures(rs), M.hub_of(led), ps,
              L.pins(led), e))))

law walk_resolved:
  for +text: String
  for wk: P.Walk
  for +led: M.Read
  for +listing: W.Listing
  for +js: List<&2, W.Judged>
  for e: {P.Doc{text} == P.doc.walk(wk, led, listing, P.table(led, js), js) : P.Doc}
  {resolved(led, js, listing, P.walk.packs(wk)) == True{} : Bool}

def walk_resolved(text, wk, led, listing, js, e):
  match wk:
    case P.Walk{_queue, +ps, +asks, +bad}:
      bad_resolved(text, String.is_empty(bad), bad, asks, led, listing, js, ps, e)

law gap_resolved:
  for +text: String
  for clean: Bool
  for +gap: String
  for +wk: P.Walk
  for +led: M.Read
  for +listing: W.Listing
  for +js: List<&2, W.Judged>
  for e: {P.Doc{text} == P.doc.gap(clean, gap, wk, led, listing, P.table(led, js), js) : P.Doc}
  {resolved(led, js, listing, P.walk.packs(wk)) == True{} : Bool}

def gap_resolved(text, clean, gap, wk, led, listing, js, e):
  match clean:
    case True{}:
      walk_resolved(text, wk, led, listing, js, e)
    case False{}:
      Made.stopped(text, gap, resolved(led, js, listing, P.walk.packs(wk)), e)

law stop_resolved:
  for +text: String
  for clean: Bool
  for +stop: String
  for +led: M.Read
  for +listing: W.Listing
  for +js: List<&2, W.Judged>
  for e: {P.Doc{text} == P.decide.stop(clean, stop, led, listing, js) : P.Doc}
  {resolved(led, js, listing, P.walk.packs(P.walk.of(led, listing, P.table(led, js), js))) == True{} : Bool}

def stop_resolved(text, clean, stop, led, listing, js, e):
  match clean:
    case True{}:
      gap_resolved(text, String.is_empty(P.need.why(led)), P.need.why(led),
        P.walk.of(led, listing, P.table(led, js), js), led, listing, js, e)
    case False{}:
      Made.stopped(text, stop,
        resolved(led, js, listing, P.walk.packs(P.walk.of(led, listing, P.table(led, js), js))), e)

# LAW: a name a package of a list imports is among the names they import
law packs_hold:
  for +js: List<&2, W.Judged>
  for ps: List<&2, L.Pack>
  for +pack: String
  for +nv: String
  for h: {L.has(ps, pack) == True{} : Bool}
  for +i: {L.seen.holds(L.kids.named(P.pack.srcs(P.look(js, pack))), nv) == True{} : Bool}
  {L.seen.holds(P.packs.named(js, ps), nv) == True{} : Bool}

def packs_hold(js, ps, pack, nv, h, i):
  match ps:
    case []:
      Eq.bit.absurd(&2, {L.seen.holds(P.packs.named(js, []), nv) == True{} : Bool}, h)
    case +x <> +t:
      +own = L.kids.named(P.pack.srcs(P.look(js, L.pack.hash(x))))
      R.any_both(String.eq(pack, L.pack.hash(x)), L.has(t, pack), L.seen.holds(P.packs.named(js, x <> t), nv),
        a => R.holds_left(own, P.packs.named(js, t), nv,
          (%Str.string_eq_true(pack, L.pack.hash(x), a)
            : {L.seen.holds(L.kids.named(P.pack.srcs(P.look(js, _))), nv) == True{} : Bool}
            i)),
        b => R.holds_right(own, P.packs.named(js, t), nv, packs_hold(js, t, pack, nv, b, i)), h)

# LAW: a lock that was made resolved every name a package it holds imports
law imported_resolved:
  for +text: String
  for +led: M.Read
  for +stop: String
  for +listing: W.Listing
  for +js: List<&2, W.Judged>
  for made: {P.Doc{text} == P.decide(W.Inputs{led, stop, listing, js}) : P.Doc}
  for +pack: String
  for h: {L.has(P.walk.packs(P.walk.of(led, listing, P.table(led, js), js)), pack) == True{} : Bool}
  for +nv: String
  for i: {L.seen.holds(L.kids.named(P.pack.srcs(P.look(js, pack))), nv) == True{} : Bool}
  {String.is_empty(L.name.find(P.table(led, js), nv)) == False{} : Bool}

def imported_resolved(text, led, stop, listing, js, made, pack, h, nv, i):
  +ns = P.table(led, js)
  +ps = P.walk.packs(P.walk.of(led, listing, ns, js))
  Eq.not.true(String.is_empty(L.name.find(ns, nv)),
    none_missing(need(led, js, listing, ps), ns, nv, full_need(led, js, listing, ps),
      stop_resolved(text, String.is_empty(stop), stop, led, listing, js, made),
      R.holds_right(P.roots.named(P.listing.files(listing)), P.named.far(led, js, ps), nv,
        R.holds_right(L.ledger.tools(led), P.packs.named(js, ps), nv, packs_hold(js, ps, pack, nv, h, i)))))
