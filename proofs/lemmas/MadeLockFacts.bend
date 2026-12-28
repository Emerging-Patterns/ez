# what is known of a lock that was made: its walk settled, and so did the
# walk of every hub tool
import Base
import ../../src/check/eq.bend as Eq
import ../../src/check/str.bend as Str
import ../../src/ledger/manifest.bend as M
import ../../src/lock/lock.bend as L
import ../../src/lock/world.bend as W
import ../../src/lock/plan.bend as P
import ./WalkReach.bend as R

# whether a lock was made. Proof vocabulary.
def is_made(doc: P.Doc) -> Bool:
  match doc:
    case P.Doc{_text}:
      True{}
    case P.Stop{_why}:
      False{}

# LAW: a lock that stopped was not made
law stopped:
  for text: String
  for why: String
  for goal: Bool
  for e: {P.Doc{text} == P.Stop{why} : P.Doc}
  {goal == True{} : Bool}

def stopped(text, why, goal, e):
  Eq.bit.absurd2(&2, {goal == True{} : Bool},
    Equal.cong(P.Doc, Bool, d => is_made(d), P.Doc{text}, P.Stop{why}, e))

# LAW: a lock is made of a walk with nothing left to ask
law asks_none:
  for text: String
  for asks: List<&2, String>
  for +ns: List<&2, L.Name>
  for +cs: List<&2, L.Closure>
  for +hub: String
  for +ps: List<&2, L.Pack>
  for +pn: L.Pins
  for e: {P.Doc{text} == P.doc.asks(asks, ns, cs, hub, ps, pn) : P.Doc}
  {List.is_empty(&2, String, asks) == True{} : Bool}

def asks_none(text, asks, _ns, _cs, _hub, _ps, _pn, e):
  match asks:
    case []:
      {==}
    case +ask <> _tl:
      stopped(text, "ez: " ++ ask ++ " was never read, so there is nothing to lock it from", False{}, e)

# LAW: and of names nothing is wrong with
law named_none:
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
  for e: {P.Doc{text} == P.doc.named(clean, why, asks, L.name.pairs(ns, need), cs, hub, ps, pn) : P.Doc}
  {Bool.and(clean, List.is_empty(&2, String, asks)) == True{} : Bool}

def named_none(text, clean, why, asks, ns, need, cs, hub, ps, pn, e):
  match clean:
    case True{}:
      asks_none(text, asks, L.name.pairs(ns, need), cs, hub, ps, pn, e)
    case False{}:
      stopped(text, why, False{}, e)

# LAW: nothing wrong is nothing wrong with what was looked at last
law then_last:
  for first: String
  for +last: String
  for e: {String.is_empty(P.why.then(first, _u => last)) == True{} : Bool}
  {String.is_empty(last) == True{} : Bool}

def then_last(first, last, e):
  match first:
    case SNil{}:
      e
    case SCon{+c, +cs}:
      Eq.bit.absurd(&2, {String.is_empty(last) == True{} : Bool}, e)

# whether the walk of a lock settled, and the walk of every hub tool of its
# ledger did. Proof vocabulary.
def sound(+led: M.Read, +js: List<&2, W.Judged>, wk: P.Walk) -> Bool:
  Bool.and(R.settled(wk), String.is_empty(P.reaches.why(P.reaches(P.table(led, js), js, L.ledger.tools(led)))))

# LAW: a lock of a walk's parts was made of a walk that settled
law bad_sound:
  for +text: String
  for clean: Bool
  for +bad: String
  for +asks: List<&2, String>
  for +led: M.Read
  for +listing: W.Listing
  for +js: List<&2, W.Judged>
  for +ps: List<&2, L.Pack>
  for +e: {P.Doc{text} == P.doc.bad(clean, bad, asks, led, listing, P.table(led, js), js, ps) : P.Doc}
  {Bool.and(Bool.and(clean, List.is_empty(&2, String, asks)),
    String.is_empty(P.reaches.why(P.reaches(P.table(led, js), js, L.ledger.tools(led))))) == True{} : Bool}

def bad_sound(text, clean, bad, asks, led, listing, js, ps, e):
  match clean:
    case False{}:
      stopped(text, bad, False{}, e)
    case True{}:
      +ns = P.table(led, js)
      +fs = P.listing.files(listing)
      +need = List.append(&2, String, P.roots.named(fs), P.named.far(led, js, ps))
      +rs = P.reaches(ns, js, L.ledger.tools(led))
      +first = P.names.why(L.ledger.names(led), ns, js, P.roots.named(fs), need)
      +why = P.why.then(first, _u => P.reaches.why(rs))
      +got = named_none(text, String.is_empty(why), why, asks, ns, need, P.closures(rs), M.hub_of(led), ps, L.pins(led),
        e)
      Str.and_true(List.is_empty(&2, String, asks), String.is_empty(P.reaches.why(rs)),
        Eq.and.right(String.is_empty(why), List.is_empty(&2, String, asks), got),
        then_last(first, P.reaches.why(rs), Eq.and.left(String.is_empty(why), List.is_empty(&2, String, asks), got)))

law walk_sound:
  for +text: String
  for wk: P.Walk
  for +led: M.Read
  for +listing: W.Listing
  for +js: List<&2, W.Judged>
  for e: {P.Doc{text} == P.doc.walk(wk, led, listing, P.table(led, js), js) : P.Doc}
  {sound(led, js, wk) == True{} : Bool}

def walk_sound(text, wk, led, listing, js, e):
  match wk:
    case P.Walk{_queue, +ps, +asks, +bad}:
      bad_sound(text, String.is_empty(bad), bad, asks, led, listing, js, ps, e)

law gap_sound:
  for +text: String
  for clean: Bool
  for +gap: String
  for +wk: P.Walk
  for +led: M.Read
  for +listing: W.Listing
  for +js: List<&2, W.Judged>
  for e: {P.Doc{text} == P.doc.gap(clean, gap, wk, led, listing, P.table(led, js), js) : P.Doc}
  {sound(led, js, wk) == True{} : Bool}

def gap_sound(text, clean, gap, wk, led, listing, js, e):
  match clean:
    case True{}:
      walk_sound(text, wk, led, listing, js, e)
    case False{}:
      stopped(text, gap, sound(led, js, wk), e)

law stop_sound:
  for +text: String
  for clean: Bool
  for +stop: String
  for +led: M.Read
  for +listing: W.Listing
  for +js: List<&2, W.Judged>
  for e: {P.Doc{text} == P.decide.stop(clean, stop, led, listing, js) : P.Doc}
  {sound(led, js, P.walk.of(led, listing, P.table(led, js), js)) == True{} : Bool}

def stop_sound(text, clean, stop, led, listing, js, e):
  match clean:
    case True{}:
      gap_sound(text, String.is_empty(P.need.why(led)), P.need.why(led),
        P.walk.of(led, listing, P.table(led, js), js), led, listing, js, e)
    case False{}:
      stopped(text, stop, sound(led, js, P.walk.of(led, listing, P.table(led, js), js)), e)

# LAW: a lock that was made is one whose walks all settled
law made_sound:
  for +text: String
  for +led: M.Read
  for +stop: String
  for +listing: W.Listing
  for +js: List<&2, W.Judged>
  for made: {P.Doc{text} == P.decide(W.Inputs{led, stop, listing, js}) : P.Doc}
  {sound(led, js, P.walk.of(led, listing, P.table(led, js), js)) == True{} : Bool}

def made_sound(text, led, stop, listing, js, made):
  stop_sound(text, String.is_empty(stop), stop, led, listing, js, made)

# LAW: a walk with nothing to say settled
law why_settled:
  for wk: P.Walk
  for e: {String.is_empty(P.walk.why(wk)) == True{} : Bool}
  {R.settled(wk) == True{} : Bool}

def why_settled(wk, e):
  match wk:
    case P.Walk{_qu, _ps, as, bad}:
      match as bad:
        case Nil{} +b:
          Str.and_true(String.is_empty(b), True{}, e, {==})
        case Con{+a, _t} SNil{}:
          Eq.bit.absurd(&2, {False{} == True{} : Bool}, e)
        case Con{+a, _t} SCon{+c, +cs}:
          e

# LAW: no reason to stop is none for the first walk, nor for the rest
law why_both:
  for one: String
  for +rest: String
  for e: {String.is_empty(Bool.pick(String, String.is_empty(one), rest, one)) == True{} : Bool}
  {Bool.and(String.is_empty(one), String.is_empty(rest)) == True{} : Bool}

def why_both(one, rest, e):
  match one:
    case SNil{}:
      e
    case SCon{+c, +cs}:
      e

# LAW: so when no hub tool's walk stops the lock, each one settled
law reach_settled:
  for +ns: List<&2, L.Name>
  for +js: List<&2, W.Judged>
  for nvs: List<&2, String>
  for +nv: String
  for +e: {String.is_empty(P.reaches.why(P.reaches(ns, js, nvs))) == True{} : Bool}
  for h: {L.seen.holds(nvs, nv) == True{} : Bool}
  {R.settled(P.reach.of(ns, js, L.name.find(ns, nv))) == True{} : Bool}

def reach_settled(ns, js, nvs, nv, e, h):
  match nvs:
    case []:
      Eq.bit.absurd(&2, {R.settled(P.reach.of(ns, js, L.name.find(ns, nv))) == True{} : Bool}, h)
    case +x <> +t:
      +here = P.walk.why(P.reach.of(ns, js, L.name.find(ns, x)))
      +rest = P.reaches.why(P.reaches(ns, js, t))
      +both = why_both(here, rest, e)
      R.any_both(String.eq(x, nv), L.seen.holds(t, nv), R.settled(P.reach.of(ns, js, L.name.find(ns, nv))),
        a => (%Str.string_eq_true(x, nv, a) : {R.settled(P.reach.of(ns, js, L.name.find(ns, _))) == True{} : Bool}
          why_settled(P.reach.of(ns, js, L.name.find(ns, x)),
            Eq.and.left(String.is_empty(here), String.is_empty(rest), both))),
        b => reach_settled(ns, js, t, nv, Eq.and.right(String.is_empty(here), String.is_empty(rest), both), b), h)

# LAW: so the walk of a lock that was made settled
law lock_settled:
  for +text: String
  for +led: M.Read
  for +stop: String
  for +listing: W.Listing
  for +js: List<&2, W.Judged>
  for made: {P.Doc{text} == P.decide(W.Inputs{led, stop, listing, js}) : P.Doc}
  {R.settled(P.walk.of(led, listing, P.table(led, js), js)) == True{} : Bool}

def lock_settled(text, led, stop, listing, js, made):
  +wk = P.walk.of(led, listing, P.table(led, js), js)
  Eq.and.left(R.settled(wk), String.is_empty(P.reaches.why(P.reaches(P.table(led, js), js, L.ledger.tools(led)))),
    made_sound(text, led, stop, listing, js, made))

# LAW: and so did the walk of each hub tool
law tool_settled:
  for +text: String
  for +led: M.Read
  for +stop: String
  for +listing: W.Listing
  for +js: List<&2, W.Judged>
  for made: {P.Doc{text} == P.decide(W.Inputs{led, stop, listing, js}) : P.Doc}
  for +nv: String
  for pinned: {L.seen.holds(L.ledger.tools(led), nv) == True{} : Bool}
  {R.settled(P.reach.of(P.table(led, js), js, L.name.find(P.table(led, js), nv))) == True{} : Bool}

def tool_settled(text, led, stop, listing, js, made, nv, pinned):
  +wk = P.walk.of(led, listing, P.table(led, js), js)
  +ns = P.table(led, js)
  reach_settled(ns, js, L.ledger.tools(led), nv,
    Eq.and.right(R.settled(wk), String.is_empty(P.reaches.why(P.reaches(ns, js, L.ledger.tools(led)))),
      made_sound(text, led, stop, listing, js, made)), pinned)
