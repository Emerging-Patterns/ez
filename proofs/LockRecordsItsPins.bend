# proofs of laws/LockRecordsItsPins.bend
import Base
import ../src/toml/toml.bend as T
import ../src/ledger/manifest.bend as M
import ../src/check/eq.bend as Eq
import ../src/lock/lock.bend as L
import ../src/lock/world.bend as W
import ../src/lock/plan.bend as P
import ../laws/LockRecordsItsPins.bend as Laws

def Laws.pins_are_ledgers(_name, _entry, _bin, _hub, _pubas, _pubver, _ds, _ts):
  {==}

def Laws.pins_in_order(_ds, _ts):
  {==}

def Laws.hub_recorded(_name, _hash, _entry, _nv, _tl):
  {==}

def Laws.git_recorded(_name, _hash, _entry, _url, _rev, _tag, _root, _nar, _vend, _tl):
  {==}

def Laws.member_unrecorded(_name, _hash, _entry, _path, _nv, _tl):
  {==}

def Laws.vendor_unrecorded(_hash, _entry, _url, _rev, _tag, _root, _nar, _v1, _v2):
  {==}

# whether a lock was made
def is_made(doc: P.Doc) -> Bool:
  match doc:
    case P.Doc{_text}:
      True{}
    case P.Stop{_why}:
      False{}

# the text of a lock that was made
def text.of(doc: P.Doc) -> String:
  match doc:
    case P.Doc{text}:
      text
    case P.Stop{_why}:
      ""

# LAW: a lock that stopped was not made
law stop_unmade:
  for text: String
  for why: String
  for +goal: String
  for e: {P.Doc{text} == P.Stop{why} : P.Doc}
  {text == goal : String}

def stop_unmade(text, why, goal, e):
  Eq.bit.absurd2(&2, {text == goal : String},
    Equal.cong(P.Doc, Bool, d => is_made(d), P.Doc{text}, P.Stop{why}, e))

# LAW: a lock made of a walk with nothing left to ask is the render
law asks_text:
  for +text: String
  for asks: List<&2, String>
  for +ns: List<&2, L.Name>
  for +cs: List<&2, L.Closure>
  for +hub: String
  for +ps: List<&2, L.Pack>
  for +pn: L.Pins
  for +e: {P.Doc{text} == P.doc.asks(asks, ns, cs, hub, ps, pn) : P.Doc}
  {text == L.render.names(ns, cs, pn, hub, ps) : String}

# LAW: and one that can be written is written so
law lockable_text:
  for +text: String
  for ok: Bool
  for +ns: List<&2, L.Name>
  for +cs: List<&2, L.Closure>
  for +hub: String
  for +ps: List<&2, L.Pack>
  for +pn: L.Pins
  for +e: {P.Doc{text} == P.doc.lockable(ok, ns, cs, hub, ps, pn) : P.Doc}
  {text == L.render.names(ns, cs, pn, hub, ps) : String}

def lockable_text(text, ok, ns, cs, hub, ps, pn, e):
  match ok:
    case True{}:
      Equal.cong(P.Doc, String, d => text.of(d), P.Doc{text}, P.Doc{L.render.names(ns, cs, pn, hub, ps)}, e)
    case False{}:
      stop_unmade(text, P.lockable.why.named(ns, ps), L.render.names(ns, cs, pn, hub, ps), e)

def asks_text(text, asks, ns, cs, hub, ps, pn, e):
  match asks:
    case []:
      lockable_text(text, P.lockable.named(ns, cs, ps, pn, hub), ns, cs, hub, ps, pn, e)
    case ask <> _tl:
      stop_unmade(text, "ez: " ++ ask ++ " was never read, so there is nothing to lock it from",
        L.render.names(ns, cs, pn, hub, ps), e)

# LAW: a lock whose names are settled is the render of them
law named_text:
  for +text: String
  for clean: Bool
  for +why: String
  for +asks: List<&2, String>
  for +ns: List<&2, L.Name>
  for +need: List<&2, String>
  for +cs: List<&2, L.Closure>
  for +hub: String
  for +ps: List<&2, L.Pack>
  for +pn: L.Pins
  for +e: {P.Doc{text} == P.doc.named(clean, why, asks, L.name.pairs(ns, need), cs, hub, ps, pn) : P.Doc}
  {text == L.render.names(L.name.pairs(ns, need), cs, pn, hub, ps) : String}

def named_text(text, clean, why, asks, ns, need, cs, hub, ps, pn, e):
  match clean:
    case True{}:
      asks_text(text, asks, L.name.pairs(ns, need), cs, hub, ps, pn, e)
    case False{}:
      stop_unmade(text, why, L.render.names(L.name.pairs(ns, need), cs, pn, hub, ps), e)

# the render a lock over a walk's packages is. Proof vocabulary.
def render.of(+led: M.Read, listing: W.Listing, +js: List<&2, W.Judged>, +ps: List<&2, L.Pack>) -> String:
  L.render.names(Laws.names.of(led, listing, js, ps), Laws.closures.of(led, js), L.pins(led), M.hub_of(led), ps)

# LAW: a lock of a walk that found nothing wrong is the render of its packages
law bad_text:
  for +text: String
  for clean: Bool
  for +bad: String
  for +asks: List<&2, String>
  for +led: M.Read
  for +listing: W.Listing
  for +js: List<&2, W.Judged>
  for +ps: List<&2, L.Pack>
  for +e: {P.Doc{text} == P.doc.bad(clean, bad, asks, led, listing, P.table(led, js), js, ps) : P.Doc}
  {text == render.of(led, listing, js, ps) : String}

def bad_text(text, clean, bad, asks, led, listing, js, ps, e):
  match clean:
    case True{}:
      +fs = P.listing.files(listing)
      +need = List.append(&2, String, P.roots.named(fs), P.named.far(led, js, ps))
      +rs = P.reaches(P.table(led, js), js, L.ledger.tools(led))
      +why = P.why.then(P.names.why(L.ledger.names(led), P.table(led, js), js, P.roots.named(fs), need),
        _u => P.reaches.why(rs))
      named_text(text, String.is_empty(why), why, asks, P.table(led, js), need, P.closures(rs), M.hub_of(led), ps,
        L.pins(led), e)
    case False{}:
      stop_unmade(text, bad, render.of(led, listing, js, ps), e)

# LAW: a lock of a walk is the render of the packages it walked
law walk_text:
  for +text: String
  for wk: P.Walk
  for +led: M.Read
  for +listing: W.Listing
  for +js: List<&2, W.Judged>
  for +e: {P.Doc{text} == P.doc.walk(wk, led, listing, P.table(led, js), js) : P.Doc}
  {text == render.of(led, listing, js, P.walk.packs(wk)) : String}

def walk_text(text, wk, led, listing, js, e):
  match wk:
    case P.Walk{_queue, +ps, +asks, +bad}:
      bad_text(text, String.is_empty(bad), bad, asks, led, listing, js, ps, e)

# LAW: and so is one no tool pin stopped
law gap_text:
  for +text: String
  for clean: Bool
  for +gap: String
  for +wk: P.Walk
  for +led: M.Read
  for +listing: W.Listing
  for +js: List<&2, W.Judged>
  for +e: {P.Doc{text} == P.doc.gap(clean, gap, wk, led, listing, P.table(led, js), js) : P.Doc}
  {text == render.of(led, listing, js, P.walk.packs(wk)) : String}

def gap_text(text, clean, gap, wk, led, listing, js, e):
  match clean:
    case True{}:
      walk_text(text, wk, led, listing, js, e)
    case False{}:
      stop_unmade(text, gap, render.of(led, listing, js, P.walk.packs(wk)), e)

# LAW: and one no upgrade stopped
law stop_text:
  for +text: String
  for clean: Bool
  for +stop: String
  for +led: M.Read
  for +listing: W.Listing
  for +js: List<&2, W.Judged>
  for +e: {P.Doc{text} == P.decide.stop(clean, stop, led, listing, js) : P.Doc}
  {text == render.of(led, listing, js, Laws.packs.of(led, listing, js)) : String}

def stop_text(text, clean, stop, led, listing, js, e):
  match clean:
    case True{}:
      gap_text(text, String.is_empty(P.need.why(led)), P.need.why(led), P.walk.of(led, listing, P.table(led, js), js),
        led, listing, js, e)
    case False{}:
      stop_unmade(text, stop, render.of(led, listing, js, Laws.packs.of(led, listing, js)), e)

def Laws.lock_text(text, led, stop, listing, js, made):
  stop_text(text, String.is_empty(stop), stop, led, listing, js, made)
