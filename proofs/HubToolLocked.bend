# proofs of laws/HubToolLocked.bend
import Base
import ../src/check/eq.bend as Eq
import ../src/check/str.bend as Str
import ../src/ledger/manifest.bend as M
import ../src/share/pin.bend as Pin
import ../src/lock/lock.bend as L
import ../src/lock/world.bend as W
import ../src/lock/plan.bend as P
import ../laws/HubToolLocked.bend as Laws
import ../laws/LockHoldsEveryImport.bend as Held
import ../laws/HubNameResolvesToOneHash.bend as Names
import ./LockHoldsEveryImport.bend as Proved1
import ./HubNameResolvesToOneHash.bend as Proved2
import ./lemmas/WalkReach.bend as R
import ./lemmas/MadeLockFacts.bend as Made

def Laws.hub_tool_read(_full, pairs, no_git):
  %Equal.sym(String, M.value(pairs, "git"), "", no_git)
    : {M.source.named(M.value(pairs, "hub"), M.source.go(String.is_empty(_), _, M.value(pairs, "rev"),
        M.value(pairs, "tag"), M.root.or(M.value(pairs, "root")), M.value(pairs, "narHash"),
        M.flag(M.value(pairs, "vendor")))) == M.Hub{M.value(pairs, "hub")} : M.Source}
  {==}

def Laws.hub_tool_is_pinned(name, _entry, _bin, nv, named):
  %Equal.sym(Bool, String.is_empty(nv), False{}, named)
    : {Bool.pick(String, _, "ez: tools." ++ name ++ " names no hub and no git", "") == "" : String}
  {==}

def Laws.sourceless_tool_refused(_name, _entry, _bin):
  {==}

# A hub tool's name is one the walk starts from, so its package is held as
# any root is.
def Laws.hub_tool_in_lock(text, led, stop, fs, js, made, nv, pinned, resolved):
  +ns = P.table(led, js)
  +nvs = List.append(&2, String, P.roots.named(fs), L.ledger.tools(led))
  Held.lock_holds_roots(text, led, stop, fs, js, made, L.name.find(ns, nv),
    R.holds_right(P.roots(fs), L.name.hashes(ns, nvs), L.name.find(ns, nv),
      Names.named_kid_queued(ns, nvs, nv, R.holds_right(P.roots.named(fs), L.ledger.tools(led), nv, pinned), resolved)))

# A tool's closure is a settled walk of its own, begun at its package.
def Laws.closure_holds_tool(text, led, stop, listing, js, made, nv, pinned):
  +ns = P.table(led, js)
  +hash = L.name.find(ns, nv)
  R.walk_holds(P.walk.fuel([hash], ns, js), [], ns, js, P.Walk{[hash], [], [], ""}, hash,
    Made.tool_settled(text, led, stop, listing, js, made, nv, pinned),
    R.known_queued([hash], [], [], hash, R.holds_head(hash, [])))

def Laws.closure_holds_imports(text, led, stop, listing, js, made, nv, pinned, pack, in_closure, hash, imports):
  +ns = P.table(led, js)
  +root = L.name.find(ns, nv)
  R.walk_closed(P.walk.fuel([root], ns, js), [], ns, js, [root], pack, hash,
    Made.tool_settled(text, led, stop, listing, js, made, nv, pinned), in_closure, imports)

# ---------------------------------------------------------------------------
# a closure stays inside its lock

# LAW: every import of a package a made lock holds is held, taken together
law kids_within:
  for +text: String
  for +led: M.Read
  for +stop: String
  for +fs: List<&2, W.Source>
  for +js: List<&2, W.Judged>
  for +made: {P.Doc{text} == P.decide(W.Inputs{led, stop, W.Listed{fs}, js}) : P.Doc}
  for +pack: String
  for +in_lock: {L.has(Held.held(led, fs, js), pack) == True{} : Bool}
  for xs: List<&2, String>
  for +some: {R.among(Held.imported(P.table(led, js), js, pack), xs) == True{} : Bool}
  {R.within(Held.held(led, fs, js), xs) == True{} : Bool}

def kids_within(text, led, stop, fs, js, made, pack, in_lock, xs, some):
  match xs:
    case []:
      {==}
    case +h <> +t:
      +all = Held.imported(P.table(led, js), js, pack)
      +ms = Held.held(led, fs, js)
      Str.and_true(L.has(ms, h), R.within(ms, t),
        Held.lock_holds_imports(text, led, stop, fs, js, made, pack, in_lock, h,
          Eq.and.left(L.seen.holds(all, h), R.among(all, t), some)),
        kids_within(text, led, stop, fs, js, made, pack, in_lock, t,
          Eq.and.right(L.seen.holds(all, h), R.among(all, t), some)))

# LAW: a package looked up from inside the lock leaves the walk inside it
law look_inside:
  for +text: String
  for +led: M.Read
  for +stop: String
  for +fs: List<&2, W.Source>
  for +js: List<&2, W.Judged>
  for +made: {P.Doc{text} == P.decide(W.Inputs{led, stop, W.Listed{fs}, js}) : P.Doc}
  for found: P.Look
  for +src: L.Src
  for +h: String
  for +t: List<&2, String>
  for +ps: List<&2, L.Pack>
  for +as: List<&2, String>
  for +bad: String
  for +ef: {P.look(js, h) == found : P.Look}
  for +eh: {L.has(Held.held(led, fs, js), h) == True{} : Bool}
  for +et: {R.within(Held.held(led, fs, js), t) == True{} : Bool}
  for +ep: {R.packs.within(Held.held(led, fs, js), ps) == True{} : Bool}
  {R.inside(Held.held(led, fs, js), P.step.look(found, P.table(led, js), src, h, t, ps, as, bad)) == True{} : Bool}

def look_inside(text, led, stop, fs, js, made, found, src, h, t, ps, as, bad, ef, eh, et, ep):
  match found:
    case P.Absent{}:
      Str.and_true(R.within(Held.held(led, fs, js), t), R.packs.within(Held.held(led, fs, js), ps), et, ep)
    case P.Found{v}:
      match v:
        case W.No{_why}:
          Str.and_true(R.within(Held.held(led, fs, js), t), R.packs.within(Held.held(led, fs, js), ps), et, ep)
        case W.Named{_names}:
          Str.and_true(R.within(Held.held(led, fs, js), t), R.packs.within(Held.held(led, fs, js), ps), et, ep)
        case W.Ok{+files, +ss}:
          +ms = Held.held(led, fs, js)
          +ks = L.kids.in(P.table(led, js), ss)
          Str.and_true(R.within(ms, List.append(&2, String, t, ks)), R.packs.within(ms, L.Pack{h, src, files} <> ps),
            R.within_append(ms, t, ks, et,
              (%ef : {R.within(Held.held(led, fs, js), L.kids.in(P.table(led, js), P.pack.srcs(_))) == True{} : Bool}
              kids_within(text, led, stop, fs, js, made, h, eh, Held.imported(P.table(led, js), js, h),
                R.among_self(Held.imported(P.table(led, js), js, h))))),
            Str.and_true(L.has(ms, h), R.packs.within(ms, ps), eh, ep))

law pick_inside:
  for +text: String
  for +led: M.Read
  for +stop: String
  for +fs: List<&2, W.Source>
  for +js: List<&2, W.Judged>
  for +made: {P.Doc{text} == P.decide(W.Inputs{led, stop, W.Listed{fs}, js}) : P.Doc}
  for seen: Bool
  for +orgs: List<&2, L.Origin>
  for +h: String
  for +t: List<&2, String>
  for +ps: List<&2, L.Pack>
  for +as: List<&2, String>
  for +bad: String
  for +eh: {L.has(Held.held(led, fs, js), h) == True{} : Bool}
  for +et: {R.within(Held.held(led, fs, js), t) == True{} : Bool}
  for +ep: {R.packs.within(Held.held(led, fs, js), ps) == True{} : Bool}
  {R.inside(Held.held(led, fs, js), P.step.pick(seen, orgs, P.table(led, js), js, h, P.Walk{t, ps, as, bad}))
    == True{} : Bool}

def pick_inside(text, led, stop, fs, js, made, seen, orgs, h, t, ps, as, bad, eh, et, ep):
  match seen:
    case True{}:
      Str.and_true(R.within(Held.held(led, fs, js), t), R.packs.within(Held.held(led, fs, js), ps), et, ep)
    case False{}:
      look_inside(text, led, stop, fs, js, made, P.look(js, h), L.origin(orgs, h), h, t, ps, as, bad, {==}, eh, et, ep)

# LAW: a step from inside the lock stays inside it
law step_inside:
  for +text: String
  for +led: M.Read
  for +stop: String
  for +fs: List<&2, W.Source>
  for +js: List<&2, W.Judged>
  for +made: {P.Doc{text} == P.decide(W.Inputs{led, stop, W.Listed{fs}, js}) : P.Doc}
  for +orgs: List<&2, L.Origin>
  for wk: P.Walk
  for +e: {R.inside(Held.held(led, fs, js), wk) == True{} : Bool}
  {R.inside(Held.held(led, fs, js), P.walk.step(orgs, P.table(led, js), js, wk)) == True{} : Bool}

def step_inside(text, led, stop, fs, js, made, orgs, wk, e):
  match wk:
    case P.Walk{qu, +ps, +as, +bad}:
      match qu:
        case []:
          e
        case +h <> +t:
          +ms = Held.held(led, fs, js)
          +eq = Eq.and.left(R.within(ms, h <> t), R.packs.within(ms, ps), e)
          pick_inside(text, led, stop, fs, js, made, Bool.or(L.has(ps, h), L.seen.holds(as, h)), orgs, h, t, ps, as,
            bad, Eq.and.left(L.has(ms, h), R.within(ms, t), eq), Eq.and.right(L.has(ms, h), R.within(ms, t), eq),
            Eq.and.right(R.within(ms, h <> t), R.packs.within(ms, ps), e))

# LAW: and so does a walk
law walk_inside:
  for +text: String
  for +led: M.Read
  for +stop: String
  for +fs: List<&2, W.Source>
  for +js: List<&2, W.Judged>
  for +made: {P.Doc{text} == P.decide(W.Inputs{led, stop, W.Listed{fs}, js}) : P.Doc}
  for fuel: Nat
  for +orgs: List<&2, L.Origin>
  for +wk: P.Walk
  for +e: {R.inside(Held.held(led, fs, js), wk) == True{} : Bool}
  {R.inside(Held.held(led, fs, js), P.walk(fuel, orgs, P.table(led, js), js, wk)) == True{} : Bool}

law more_inside:
  for +ms: List<&2, L.Pack>
  for done: Bool
  for +f: Nat
  for +orgs: List<&2, L.Origin>
  for +ns: List<&2, L.Name>
  for +js: List<&2, W.Judged>
  for +wk: P.Walk
  for e: {R.inside(ms, wk) == True{} : Bool}
  for ih: {R.inside(ms, P.walk(f, orgs, ns, js, P.walk.step(orgs, ns, js, wk))) == True{} : Bool}
  {R.inside(ms, P.walk.more(done, wk, now => P.walk(f, orgs, ns, js, P.walk.step(orgs, ns, js, now))))
    == True{} : Bool}

def more_inside(_ms, done, _f, _orgs, _ns, _js, _wk, e, ih):
  match done:
    case True{}:
      e
    case False{}:
      ih

law out_inside:
  for +ms: List<&2, L.Pack>
  for done: Bool
  for wk: P.Walk
  for e: {R.inside(ms, wk) == True{} : Bool}
  {R.inside(ms, P.walk.out(done, wk)) == True{} : Bool}

def out_inside(_ms, done, wk, e):
  match done:
    case True{}:
      e
    case False{}:
      match wk:
        case P.Walk{_qu, _ps, _as, _bad}:
          e

def walk_inside(text, led, stop, fs, js, made, fuel, orgs, wk, e):
  match fuel:
    case 0n:
      out_inside(Held.held(led, fs, js), P.walk.done(wk), wk, e)
    case 1n+f:
      +g = f
      more_inside(Held.held(led, fs, js), P.walk.done(wk), g, orgs, P.table(led, js), js, wk, e,
        walk_inside(text, led, stop, fs, js, made, g, orgs, P.walk.step(orgs, P.table(led, js), js, wk),
          step_inside(text, led, stop, fs, js, made, orgs, wk, e)))

# LAW: a walk inside a list resolved nothing outside it
law inside_has:
  for +ms: List<&2, L.Pack>
  for wk: P.Walk
  for +x: String
  for e: {R.inside(ms, wk) == True{} : Bool}
  for h: {L.has(P.walk.packs(wk), x) == True{} : Bool}
  {L.has(ms, x) == True{} : Bool}

def inside_has(ms, wk, x, e, h):
  match wk:
    case P.Walk{+qu, +ps, _as, _bad}:
      R.packs_within_has(ms, ps, x, Eq.and.right(R.within(ms, qu), R.packs.within(ms, ps), e), h)

def Laws.closure_in_lock(text, led, stop, fs, js, made, nv, pinned, resolved, hash, in_closure):
  +ns = P.table(led, js)
  +root = L.name.find(ns, nv)
  +ms = Held.held(led, fs, js)
  +wk : P.Walk = P.Walk{[root], [], [], ""}
  +has = Laws.hub_tool_in_lock(text, led, stop, fs, js, made, nv, pinned, resolved)
  inside_has(ms, P.reach.of(ns, js, root), hash,
    walk_inside(text, led, stop, fs, js, made, P.walk.fuel([root], ns, js), [], wk,
      Str.and_true(R.within(ms, [root]), True{}, Str.and_true(L.has(ms, root), True{}, has, {==}), {==})),
    in_closure)
