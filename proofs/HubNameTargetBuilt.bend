# proofs of laws/HubNameTargetBuilt.bend
import Base
import ../src/check/eq.bend as Eq
import ../src/check/str.bend as Str
import ../src/toml/toml.bend as T
import ../src/ledger/manifest.bend as M
import ../src/ledger/render.bend as Rend
import ../src/lock/lock.bend as L
import ../src/lock/world.bend as LW
import ../src/lock/open.bend as Open
import ../src/lock/up.bend as Up
import ../src/lock/book.bend as Book
import ../src/ez/target.bend as Tgt
import ../src/tool/world.bend as TW
import ../src/tool/plan.bend as TP
import ../src/tool/named.bend as N
import ../laws/HubNameTargetBuilt.bend as Laws
import ../laws/TargetClassified.bend as Classified
import ./TargetClassified.bend as Proved1

# ---------------------------------------------------------------------------
# what a target asks for

def Laws.name_asks_for_package(w, m, p, led, free, path, ok):
  +word = TW.target(w)
  %Equal.sym(M.Read, TW.project(w), M.Good{m}, led) : {N.asked.read(_, word) == word : String}
  %Equal.sym(Bool, TP.unpinned(m, word), True{}, free) : {N.asked.free(_, word) == word : String}
  %Equal.sym(Tgt.Aim, Tgt.aim(word), Tgt.Named{word}, Classified.aim_named(word, p, path, ok))
    : {N.named.of(_) == word : String}
  {==}

# LAW: a target that asks for no package is left as it was given
law none_given:
  for +w: TW.World
  for none: {N.asked(w) == "" : String}
  {N.begin(w) == N.Given{} : N.Begin}

def none_given(w, none):
  %Equal.sym(String, N.asked(w), "", none) : {N.begin.at(String.is_empty(_), _, w) == N.Given{} : N.Begin}
  {==}

# LAW: a word that is no hub name names no package
law other_names_none:
  for aim: Tgt.Aim
  for other: {Tgt.aim.named(aim) == False{} : Bool}
  {N.named.of(aim) == "" : String}

def other_names_none(aim, other):
  match aim:
    case Tgt.Named{+nv}:
      Eq.bit.absurd2(&2, {nv == "" : String}, other)
    case Tgt.Placed{_place}:
      {==}

# LAW: whether or not the ledger pins it
law other_asks_none:
  for free: Bool
  for +word: String
  for other: {Tgt.aim.named(Tgt.aim(word)) == False{} : Bool}
  {N.asked.free(free, word) == "" : String}

def other_asks_none(free, word, other):
  match free:
    case True{}:
      other_names_none(Tgt.aim(word), other)
    case False{}:
      {==}

def Laws.other_target_given(w, m, led, other):
  +word = TW.target(w)
  none_given(w,
    (%Equal.sym(M.Read, TW.project(w), M.Good{m}, led) : {N.asked.read(_, word) == "" : String}
    other_asks_none(TP.unpinned(m, word), word, other)))

def Laws.pinned_target_given(w, m, led, pinned):
  +word = TW.target(w)
  none_given(w,
    (%Equal.sym(M.Read, TW.project(w), M.Good{m}, led) : {N.asked.read(_, word) == "" : String}
    %Equal.sym(Bool, TP.unpinned(m, word), False{}, pinned) : {N.asked.free(_, word) == "" : String}
    {==}))

# ---------------------------------------------------------------------------
# where a command begins

def Laws.name_begins(w, root, asks, links, cache, ok):
  +hub = M.hub_of(TW.project(w))
  +nv = N.asked(w)
  +goal : N.Begin = N.Named{hub, nv, root ++ "/" ++ TP.hub.slug(hub, nv) ++ "/ez.lock.toml"}
  %Equal.sym(Bool, String.is_empty(nv), False{}, asks) : {N.begin.at(_, nv, w) == goal : N.Begin}
  %Equal.sym(Bool, Laws.linkless(w), False{}, links)
    : {N.begin.bin(_, TW.cache.of(w), hub, nv) == goal : N.Begin}
  %Equal.sym(Maybe<&2, String>, TW.cache.of(w), Some{root}, cache) : {N.begin.root(_, hub, nv) == goal : N.Begin}
  %Equal.sym(Bool, N.hub.ok(hub, nv), True{}, ok) : {N.begin.hub(_, root, hub, nv) == goal : N.Begin}
  {==}

def Laws.linkless_name_asks_nothing(w, asks, links):
  +hub = M.hub_of(TW.project(w))
  +nv = N.asked(w)
  %Equal.sym(Bool, String.is_empty(nv), False{}, asks)
    : {N.begin.at(_, nv, w) == N.Homeless{hub, nv} : N.Begin}
  %Equal.sym(Bool, Laws.linkless(w), True{}, links)
    : {N.begin.bin(_, TW.cache.of(w), hub, nv) == N.Homeless{hub, nv} : N.Begin}
  {==}

# LAW: with nowhere to keep it, a package is asked for nowhere
law rootless_homeless:
  for nowhere: Bool
  for +hub: String
  for +nv: String
  {N.begin.bin(nowhere, None{}, hub, nv) == N.Homeless{hub, nv} : N.Begin}

def rootless_homeless(nowhere, _hub, _nv):
  match nowhere:
    case True{}:
      {==}
    case False{}:
      {==}

def Laws.homeless_name_asks_nothing(w, asks, cache):
  +hub = M.hub_of(TW.project(w))
  +nv = N.asked(w)
  %Equal.sym(Bool, String.is_empty(nv), False{}, asks)
    : {N.begin.at(_, nv, w) == N.Homeless{hub, nv} : N.Begin}
  %Equal.sym(Maybe<&2, String>, TW.cache.of(w), None{}, cache)
    : {N.begin.bin(Laws.linkless(w), _, hub, nv) == N.Homeless{hub, nv} : N.Begin}
  rootless_homeless(Laws.linkless(w), hub, nv)

def Laws.bad_hub_refused(w, root, asks, links, cache, bad):
  +hub = M.hub_of(TW.project(w))
  +nv = N.asked(w)
  +fits = Rend.renderable(N.model(hub, nv))
  %Equal.sym(Bool, String.is_empty(nv), False{}, asks) : {Laws.refused(N.begin.at(_, nv, w)) == True{} : Bool}
  %Equal.sym(Bool, Laws.linkless(w), False{}, links)
    : {Laws.refused(N.begin.bin(_, TW.cache.of(w), hub, nv)) == True{} : Bool}
  %Equal.sym(Maybe<&2, String>, TW.cache.of(w), Some{root}, cache)
    : {Laws.refused(N.begin.root(_, hub, nv)) == True{} : Bool}
  %Equal.sym(Bool, Tgt.slug.ok(TP.hub.slug(hub, nv)), False{}, bad)
    : {Laws.refused(N.begin.hub(Bool.and(fits, _), root, hub, nv)) == True{} : Bool}
  %Equal.sym(Bool, Bool.and(fits, False{}), False{}, Str.and_false(fits))
    : {Laws.refused(N.begin.hub(_, root, hub, nv)) == True{} : Bool}
  {==}

# ---------------------------------------------------------------------------
# the project it is built as

def Laws.name_ledger_is_one_tool(w, hub, nv, lock, fit, rb):
  match w lock:
    case TW.World{_act, _target, _want, _here, _env, _bend, _project, _lock, _rs, _ups} None{}:
      +mm = N.model(hub, nv)
      %Equal.sym(M.Read, M.parse(Rend.show(mm)), M.Good{mm}, rb(fit))
        : {Book.pinned("", _, Book.none()) == M.Good{mm} : M.Read}
      {==}
    case TW.World{_act, _target, _want, _here, _env, _bend, _project, _lock, _rs, _ups} Some{+body}:
      +mm = N.model(hub, nv)
      %Equal.sym(M.Read, M.parse(Rend.show(mm)), M.Good{mm}, rb(fit))
        : {Book.pinned("", _, Book.pins.read(body)) == M.Good{mm} : M.Read}
      {==}

def Laws.name_lock_made_alone(_w, hub, nv, fit, rb):
  +mm = N.model(hub, nv)
  +book = Book.alone(Rend.show(mm))
  +rs : List<&2, LW.Reply> = [LW.Reply{LW.Lock{}, LW.Locked{""}}]
  +goal : LW.Inputs = LW.Inputs{M.Good{mm}, "", LW.Listed{[]}, [LW.Judged{"ez.lock.toml", LW.Named{[]}}]}
  +parses = Equal.sym(M.Read, M.parse(Rend.show(mm)), M.Good{mm}, rb(fit))
  %parses : {LW.inputs.of(Open.next.at(Open.closed(Book.filled("", _, Book.none())),
      Book.filled("", _, Book.none()), book, []), LW.Listed{[]}, rs) == goal : LW.Inputs}
  %parses : {LW.inputs.of(Up.plain(Book.pinned("", _, Book.none())), LW.Listed{[]}, rs) == goal : LW.Inputs}
  {==}

# LAW: a lock that is used holds a pin of the package asked for, and that pin
# is what is built
law pin_is_package:
  for empty: Bool
  for +held: Bool
  for rec: M.Cli
  for +ss: List<&2, T.Sect>
  for +name: String
  for +nv: String
  for +eh: {held == Book.tool.held("", M.Cli{name, "", "", M.Hub{nv}}, rec) : Bool}
  for +used: {N.whole.src(TP.pin.go(empty, held, rec, ss, name), ss) == True{} : Bool}
  {TP.pin.go(empty, held, rec, ss, name)
    == TP.HubPin{name, nv, TP.hub.hash(ss, nv), "", TP.hub.slug(L.lock.hub(ss), nv)} : TP.Src}

def pin_is_package(empty, held, rec, ss, name, nv, eh, used):
  match empty held rec:
    case True{} _ _:
      Eq.bit.absurd(&2, {TP.pin.go(True{}, held, rec, ss, name)
        == TP.HubPin{name, nv, TP.hub.hash(ss, nv), "", TP.hub.slug(L.lock.hub(ss), nv)} : TP.Src}, used)
    case False{} False{} _:
      Eq.bit.absurd(&2, {TP.pin.go(False{}, False{}, rec, ss, name)
        == TP.HubPin{name, nv, TP.hub.hash(ss, nv), "", TP.hub.slug(L.lock.hub(ss), nv)} : TP.Src}, used)
    case False{} True{} M.Cli{_rn, +re, +rb, M.Hub{+rv}}:
      +goal : TP.Src = TP.HubPin{name, nv, TP.hub.hash(ss, nv), "", TP.hub.slug(L.lock.hub(ss), nv)}
      +yes = Equal.sym(Bool, True{}, Book.tool.held("", M.Cli{name, "", "", M.Hub{nv}},
        M.Cli{_rn, re, rb, M.Hub{rv}}), eh)
      +same = Bool.and(Bool.not(String.is_empty(nv)), String.eq(nv, rv))
      +tail = Eq.and.right(String.eq("", re), Bool.and(String.eq("", rb), same), yes)
      %Str.string_eq_true(nv, rv, Eq.and.right(Bool.not(String.is_empty(nv)), String.eq(nv, rv),
          Eq.and.right(String.eq("", rb), same, tail)))
        : {TP.HubPin{name, _, TP.hub.hash(ss, _), TP.over.of(rb, re), TP.hub.slug(L.lock.hub(ss), _)}
          == goal : TP.Src}
      %Str.string_eq_true("", re, Eq.and.left(String.eq("", re), Bool.and(String.eq("", rb), same), yes))
        : {TP.HubPin{name, nv, TP.hub.hash(ss, nv), TP.over.of(rb, _), TP.hub.slug(L.lock.hub(ss), nv)}
          == goal : TP.Src}
      %Str.string_eq_true("", rb, Eq.and.left(String.eq("", rb), same, tail))
        : {TP.HubPin{name, nv, TP.hub.hash(ss, nv), TP.over.of(_, ""), TP.hub.slug(L.lock.hub(ss), nv)}
          == goal : TP.Src}
      {==}
    case False{} True{} M.Cli{+rn, +re, +rb, M.Git{+url, +rev, +tag, +root, +nar, +vend}}:
      Eq.bit.absurd(&2, {TP.pin.go(False{}, True{}, M.Cli{rn, re, rb, M.Git{url, rev, tag, root, nar, vend}}, ss, name)
        == TP.HubPin{name, nv, TP.hub.hash(ss, nv), "", TP.hub.slug(L.lock.hub(ss), nv)} : TP.Src}, used)
    case False{} True{} M.Cli{+rn, +re, +rb, M.Member{+path, +named}}:
      Eq.bit.absurd(&2, {TP.pin.go(False{}, True{}, M.Cli{rn, re, rb, M.Member{path, named}}, ss, name)
        == TP.HubPin{name, nv, TP.hub.hash(ss, nv), "", TP.hub.slug(L.lock.hub(ss), nv)} : TP.Src}, used)

# LAW: so is what a target that the project's one tool answers, or does not,
# resolves to
law pick_is_package:
  for none: Bool
  for +w: TW.World
  for +ss: List<&2, T.Sect>
  for +name: String
  for +nv: String
  for +lock: {TW.lock(w) == Some{ss} : Maybe<&2, List<&2, T.Sect>>}
  for +target: {TW.target(w) == name : String}
  for +used: {N.whole.src(TP.src.pick(none, M.Cli{name, "", "", M.Hub{nv}}, w), ss) == True{} : Bool}
  {TP.src.pick(none, M.Cli{name, "", "", M.Hub{nv}}, w)
    == TP.HubPin{name, nv, TP.hub.hash(ss, nv), "", TP.hub.slug(L.lock.hub(ss), nv)} : TP.Src}

def pick_is_package(none, w, ss, name, nv, lock, target, used):
  match none:
    case True{}:
      Eq.bit.absurd(&2, {TP.Free{Tgt.classify(TW.target(w))}
        == TP.HubPin{name, nv, TP.hub.hash(ss, nv), "", TP.hub.slug(L.lock.hub(ss), nv)} : TP.Src}, used)
    case False{}:
      +tool : M.Cli = M.Cli{name, "", "", M.Hub{nv}}
      +pin = TP.pin.in(ss, name)
      +held = Book.tool.held("", tool, pin)
      +go = TP.pin.go(String.is_empty(M.tool.name(pin)), held, pin, ss, name)
      +same : {TP.pinned(TW.lock(w), tool, TW.target(w)) == go : TP.Src} =
        (%Equal.sym(Maybe<&2, List<&2, T.Sect>>, TW.lock(w), Some{ss}, lock)
          : {TP.pinned(_, tool, TW.target(w)) == go : TP.Src}
        %Equal.sym(String, TW.target(w), name, target) : {TP.pinned(Some{ss}, tool, _) == go : TP.Src}
        {==})
      +there : {N.whole.src(go, ss) == True{} : Bool} =
        (%same : {N.whole.src(_, ss) == True{} : Bool}
        used)
      %Equal.sym(TP.Src, TP.pinned(TW.lock(w), tool, TW.target(w)), go, same)
        : {_ == TP.HubPin{name, nv, TP.hub.hash(ss, nv), "", TP.hub.slug(L.lock.hub(ss), nv)} : TP.Src}
      pin_is_package(String.is_empty(M.tool.name(pin)), held, pin, ss, name, nv, {==}, there)

# LAW: the World a kept lock is read into has that lock's tables
law kept_lock:
  for w: TW.World
  for hub: String
  for nv: String
  for body: String
  {TW.lock(N.world.of(w, hub, nv, Some{body})) == Some{T.sects(T.parse(body))} : Maybe<&2, List<&2, T.Sect>>}

def kept_lock(w, _hub, _nv, _body):
  match w:
    case TW.World{_act, _target, _want, _here, _env, _bend, _project, _lock, _rs, _ups}:
      {==}

# LAW: and the package's name for its target
law kept_target:
  for w: TW.World
  for hub: String
  for nv: String
  for body: String
  {TW.target(N.world.of(w, hub, nv, Some{body})) == N.name.of(nv) : String}

def kept_target(w, _hub, _nv, _body):
  match w:
    case TW.World{_act, _target, _want, _here, _env, _bend, _project, _lock, _rs, _ups}:
      {==}

def Laws.name_builds_package(w, hub, nv, body, fit, rb, used):
  +kept = N.world.of(w, hub, nv, Some{body})
  +ss = T.sects(T.parse(body))
  +name = N.name.of(nv)
  +tool : M.Cli = M.Cli{name, "", "", M.Hub{nv}}
  +goal : TP.Src = TP.HubPin{name, nv, TP.hub.hash(ss, nv), "", TP.hub.slug(L.lock.hub(ss), nv)}
  +none = String.is_empty(name)
  +led = Laws.name_ledger_is_one_tool(w, hub, nv, Some{body}, fit, rb)
  +lock = kept_lock(w, hub, nv, body)
  +target = kept_target(w, hub, nv, body)
  +found : {TP.src(kept) == TP.src.pick(none, tool, kept) : TP.Src} =
    (%Equal.sym(M.Read, TW.project(kept), M.Good{N.model(hub, nv)}, led)
      : {TP.src.read(_, kept) == TP.src.pick(none, tool, kept) : TP.Src}
    %Equal.sym(String, TW.target(kept), name, target)
      : {TP.src.pick(TP.unpinned(N.model(hub, nv), _), M.tool.find([tool], _), kept)
        == TP.src.pick(none, tool, kept) : TP.Src}
    %Equal.sym(Bool, String.eq(name, name), True{}, Eq.string_eq_self(name))
      : {TP.src.pick(String.is_empty(M.tool.name(M.tool.find.pick(_, tool, M.Cli{"", "", "", M.Hub{""}}))),
          M.tool.find.pick(_, tool, M.Cli{"", "", "", M.Hub{""}}), kept)
        == TP.src.pick(none, tool, kept) : TP.Src}
    {==})
  +there : {N.whole.src(TP.src.pick(none, tool, kept), ss) == True{} : Bool} =
    (%found : {N.whole.src(_, ss) == True{} : Bool}
    %lock : {N.whole.src(TP.src(kept), TP.lock.or(_)) == True{} : Bool}
    used)
  %Equal.sym(TP.Src, TP.src(kept), TP.src.pick(none, tool, kept), found) : {_ == goal : TP.Src}
  pick_is_package(none, kept, ss, name, nv, lock, target, there)

def Laws.used_lock_is_whole(w, n, nv, h, o, s, src):
  %Equal.sym(TP.Src, TP.src(w), TP.HubPin{n, nv, h, o, s}, src)
    : {N.whole.src(_, TP.lock.sects(w)) == TP.hub.whole(TP.lock.sects(w), nv, h) : Bool}
  {==}

# ---------------------------------------------------------------------------
# with nowhere to put it

def Laws.linkless_name_refused(w, hub, nv, lock, links):
  match w:
    case TW.World{+act, _target, +want, +here, +env, +bend, _project, _lock, _rs, _ups}:
      +named = TW.start(act, N.name.of(nv), want, here, env, bend, Some{N.toml(hub, nv)}, lock)
      %Equal.sym(Bool, Bool.and(TP.links.act(act), TP.none(TW.bin.of(env))), True{}, links)
        : {TP.refuses.plan(TP.plan.v(TP.decide.bin(_, named), named)) == True{} : Bool}
      {==}

# LAW: a World with no cache root is refused, with or without a link to make
law rootless_refused:
  for nowhere: Bool
  for +w: TW.World
  for cache: {TW.cache.of(w) == None{} : Maybe<&2, String>}
  {TP.refuses.plan(TP.plan.v(TP.decide.bin(nowhere, w), w)) == True{} : Bool}

def rootless_refused(nowhere, w, cache):
  match nowhere:
    case True{}:
      {==}
    case False{}:
      %Equal.sym(Maybe<&2, String>, TW.cache.of(w), None{}, cache)
        : {TP.refuses.plan(TP.plan.v(TP.decide.root(_, w), w)) == True{} : Bool}
      {==}

def Laws.homeless_name_refused(w, hub, nv, lock, cache):
  match w:
    case TW.World{+act, _target, +want, +here, TW.Env{+tb, +xb, +xc, +home, +path}, +bend, _project, _lock, _rs, _ups}:
      +env : TW.Env = TW.Env{tb, xb, xc, home, path}
      rootless_refused(Bool.and(TP.links.act(act), TP.none(TW.bin.of(env))),
        TW.start(act, N.name.of(nv), want, here, env, bend, Some{N.toml(hub, nv)}, lock), cache)
