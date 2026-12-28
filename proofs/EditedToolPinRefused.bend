# proofs of laws/EditedToolPinRefused.bend
import Base
import ../src/check/eq.bend as Eq
import ../src/check/str.bend as Str
import ../src/toml/toml.bend as T
import ../src/pkg/path.bend as Path
import ../src/ledger/manifest.bend as M
import ../src/lock/book.bend as Book
import ../src/tool/world.bend as TW
import ../src/tool/plan.bend as TP
import ../laws/EditedToolPinRefused.bend as Laws
import ./lemmas/PlannerStages.bend as M2

# ---------------------------------------------------------------------------
# a target

# LAW: a pin that is not held stops the plan, whether or not the lock has it
law go_refuses:
  for empty: Bool
  for +tool: M.Cli
  for +ss: List<&2, T.Sect>
  for +name: String
  for +w: TW.World
  {TP.refuses.plan(TP.plan.v(TP.decide.src(TP.pin.go(empty, False{}, tool, ss, name), w), w)) == True{} : Bool}

def go_refuses(empty, _tool, _ss, _name, _w):
  match empty:
    case True{}:
      {==}
    case False{}:
      {==}

def Laws.edited_pin_refused(w, m, ss, led, named, lock, edited):
  +name = TW.target(w)
  +pin = TP.pin.in(ss, name)
  +asked = M.tool.find(TP.tools.of(m), name)
  M2.gone_bin(Bool.and(TP.links.act(TW.act(w)), TP.none(TW.bin.of(TW.env(w)))), w,
    (%Equal.sym(M.Read, TW.project(w), M.Good{m}, led)
      : {TP.refuses.plan(TP.plan.v(TP.decide.src(TP.src.read(_, w), w), w)) == True{} : Bool}
    %Equal.sym(Bool, TP.unpinned(m, name), False{}, named)
      : {TP.refuses.plan(TP.plan.v(TP.decide.src(TP.src.pick(_, asked, w), w), w)) == True{} : Bool}
    %Equal.sym(Maybe<&2, List<&2, T.Sect>>, TW.lock(w), Some{ss}, lock)
      : {TP.refuses.plan(TP.plan.v(TP.decide.src(TP.pinned(_, asked, name), w), w)) == True{} : Bool}
    %Equal.sym(Bool, Book.tool.held("", asked, pin), False{}, edited)
      : {TP.refuses.plan(TP.plan.v(TP.decide.src(
          TP.pin.go(String.is_empty(M.tool.name(pin)), _, pin, ss, name), w), w)) == True{} : Bool}
    go_refuses(String.is_empty(M.tool.name(pin)), pin, ss, name, w)))

# ---------------------------------------------------------------------------
# a sync

# LAW: a scan that a later section stops is stopped, whatever this one's pin
law step_stops:
  for bad: Bool
  for +name: String
  for rest: Unit -> String
  for h: {String.is_empty(rest(Unit{})) == False{} : Bool}
  {String.is_empty(TP.sync.step(bad, name, rest)) == False{} : Bool}

def step_stops(bad, _name, _rest, h):
  match bad:
    case True{}:
      {==}
    case False{}:
      h

# LAW: and whether or not this one is held
law held_stops:
  for held: Bool
  for +name: String
  for rest: Unit -> String
  for h: {String.is_empty(rest(Unit{})) == False{} : Bool}
  {String.is_empty(TP.sync.held(held, name, rest)) == False{} : Bool}

def held_stops(held, _name, _rest, h):
  match held:
    case True{}:
      h
    case False{}:
      {==}

# LAW: a section that is not held stops the scan wherever it stands
law scan_stops:
  for ts1: List<&2, M.Cli>
  for +h: M.Cli
  for +ts2: List<&2, M.Cli>
  for +ss: List<&2, T.Sect>
  for +edited: {Book.tool.held("", h, TP.pin.in(ss, M.tool.name(h))) == False{} : Bool}
  {String.is_empty(TP.sync.check(List.append(&2, M.Cli, ts1, h <> ts2), ss)) == False{} : Bool}

def scan_stops(ts1, h, ts2, ss, edited):
  match ts1:
    case []:
      +name = M.tool.name(h)
      +pin = TP.pin.in(ss, name)
      step_stops(Bool.not(TP.sync.pinned(pin, ss)), name,
        _u => TP.sync.held(Book.tool.held("", h, pin), name, _v => TP.sync.check(ts2, ss)),
        (%Equal.sym(Bool, Book.tool.held("", h, pin), False{}, edited)
          : {String.is_empty(TP.sync.held(_, name, _v => TP.sync.check(ts2, ss))) == False{} : Bool}
        {==}))
    case +hd <> +tl:
      +name = M.tool.name(hd)
      +pin = TP.pin.in(ss, name)
      +rest = List.append(&2, M.Cli, tl, h <> ts2)
      step_stops(Bool.not(TP.sync.pinned(pin, ss)), name,
        _u => TP.sync.held(Book.tool.held("", hd, pin), name, _v => TP.sync.check(rest, ss)),
        held_stops(Book.tool.held("", hd, pin), name, _v => TP.sync.check(rest, ss),
          scan_stops(tl, h, ts2, ss, edited)))

def Laws.edited_sync_refused(text, body, m, ts1, h, ts2, led, tools, edited):
  +ss = T.sects(T.parse(body))
  +ts = List.append(&2, M.Cli, ts1, h <> ts2)
  %Equal.sym(M.Read, TW.project.of(Book.of.files(Some{text}, "", Some{body})), M.Good{m}, led)
    : {TP.sync.refuses(TP.sync.read(_, Some{ss})) == True{} : Bool}
  %Equal.sym(List<&2, M.Cli>, TP.tools.of(m), ts, tools)
    : {TP.sync.refuses(TP.sync.lock(Some{ss}, _)) == True{} : Bool}
  %Equal.sym(Bool, String.is_empty(TP.sync.check(ts, ss)), False{}, scan_stops(ts1, h, ts2, ss, edited))
    : {TP.sync.refuses(TP.sync.why(_, TP.sync.check(ts, ss), ts)) == True{} : Bool}
  {==}

# ---------------------------------------------------------------------------
# what a held pin has

def Laws.held_entry(dir, asked, rec, yes):
  match asked rec:
    case M.Cli{_an, +ae, +ab, +asrc} M.Cli{_rn, +re, +rb, +rsrc}:
      Str.string_eq_true(ae, re, Eq.and.left(String.eq(ae, re),
        Bool.and(String.eq(ab, rb), Book.source.answers(dir, asrc, rsrc)), yes))

def Laws.held_bin(dir, asked, rec, yes):
  match asked rec:
    case M.Cli{_an, +ae, +ab, +asrc} M.Cli{_rn, +re, +rb, +rsrc}:
      Str.string_eq_true(ab, rb, Eq.and.left(String.eq(ab, rb), Book.source.answers(dir, asrc, rsrc),
        Eq.and.right(String.eq(ae, re), Bool.and(String.eq(ab, rb), Book.source.answers(dir, asrc, rsrc)), yes)))

def Laws.held_source(dir, asked, rec, yes):
  match asked rec:
    case M.Cli{_an, +ae, +ab, +asrc} M.Cli{_rn, +re, +rb, +rsrc}:
      Eq.and.right(String.eq(ab, rb), Book.source.answers(dir, asrc, rsrc),
        Eq.and.right(String.eq(ae, re), Bool.and(String.eq(ab, rb), Book.source.answers(dir, asrc, rsrc)), yes))

# ---------------------------------------------------------------------------
# what `ez lock` leaves is held

# LAW: anything or true
law or_true:
  for b: Bool
  {Bool.or(b, True{}) == True{} : Bool}

def or_true(b):
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

# LAW: a value is given as a record that has the same has it
law same_if_self:
  for +s: String
  {Book.same.if(s, s) == True{} : Bool}

def same_if_self(s):
  %Equal.sym(Bool, String.eq(s, s), True{}, Eq.string_eq_self(s))
    : {Bool.or(String.is_empty(s), _) == True{} : Bool}
  or_true(String.is_empty(s))

# LAW: a pin with the ask's entry and binary is held when its source answers
law held_by_source:
  for +n: String
  for +e: String
  for +b: String
  for +a: M.Source
  for +r: M.Source
  for yes: {Book.source.answers("", a, r) == True{} : Bool}
  {Book.tool.held("", M.Cli{n, e, b, a}, M.Cli{n, e, b, r}) == True{} : Bool}

def held_by_source(_n, e, b, a, r, yes):
  %Equal.sym(Bool, String.eq(e, e), True{}, Eq.string_eq_self(e))
    : {Bool.and(_, Bool.and(String.eq(b, b), Book.source.answers("", a, r))) == True{} : Bool}
  %Equal.sym(Bool, String.eq(b, b), True{}, Eq.string_eq_self(b))
    : {Bool.and(_, Book.source.answers("", a, r)) == True{} : Bool}
  yes

# LAW: a git source answers one with its repo and tag whose commit, root and
# NAR hash agree with it
law git_answers:
  for +url: String
  for +tag: String
  for +ar: String
  for +rr: String
  for +at: String
  for +rt: String
  for +an: String
  for +rn: String
  for +va: Bool
  for +vr: Bool
  for repo: {String.is_empty(url) == False{} : Bool}
  for rev: {Book.same.if(ar, rr) == True{} : Bool}
  for root: {Book.same.root(at, rt) == True{} : Bool}
  for nar: {Book.same.if(an, rn) == True{} : Bool}
  {Book.source.answers("", M.Git{url, ar, tag, at, an, va}, M.Git{url, rr, tag, rt, rn, vr}) == True{} : Bool}

def git_answers(url, tag, ar, rr, at, rt, an, rn, _va, _vr, repo, rev, root, nar):
  +tail = Bool.and(Book.same.if(ar, rr), Bool.and(Book.same.root(at, rt), Book.same.if(an, rn)))
  %Equal.sym(Bool, String.is_empty(url), False{}, repo)
    : {Bool.and(Bool.not(_), Bool.and(Book.same.url("", url, url), Bool.and(String.eq(tag, tag), tail))) == True{}
      : Bool}
  %Equal.sym(Bool, Book.same.url("", url, url), True{}, Eq.string_eq_self(Path.anchor("", url)))
    : {Bool.and(_, Bool.and(String.eq(tag, tag), tail)) == True{} : Bool}
  %Equal.sym(Bool, String.eq(tag, tag), True{}, Eq.string_eq_self(tag)) : {Bool.and(_, tail) == True{} : Bool}
  %Equal.sym(Bool, Book.same.if(ar, rr), True{}, rev)
    : {Bool.and(_, Bool.and(Book.same.root(at, rt), Book.same.if(an, rn))) == True{} : Bool}
  %Equal.sym(Bool, Book.same.root(at, rt), True{}, root) : {Bool.and(_, Book.same.if(an, rn)) == True{} : Bool}
  nar

# LAW: a root is given as a record that has the same has it
law same_root_self:
  for +r: String
  {Book.same.root(r, r) == True{} : Bool}

def same_root_self(r):
  %Equal.sym(Bool, String.eq(M.root.or(r), M.root.or(r)), True{}, Eq.string_eq_self(M.root.or(r)))
    : {Bool.or(String.eq(M.root.or(r), "."), _) == True{} : Bool}
  or_true(String.eq(M.root.or(r), "."))

def Laws.locked_git_held(n, e, b, url, rev, tag, root, nar, va, vr, repo):
  held_by_source(n, e, b, M.Git{url, "", tag, "", "", va}, M.Git{url, rev, tag, root, nar, vr},
    git_answers(url, tag, "", rev, "", root, "", nar, va, vr, repo, {==}, {==}, {==}))

def Laws.locked_git_filled_held(n, e, b, url, rev, tag, root, nar, va, vr, repo):
  +rt = M.root.or(root)
  held_by_source(n, e, b, M.Git{url, rev, tag, rt, nar, va}, M.Git{url, rev, tag, rt, nar, vr},
    git_answers(url, tag, rev, rev, rt, rt, nar, nar, va, vr, repo, same_if_self(rev), same_root_self(rt),
      same_if_self(nar)))

def Laws.locked_hub_held(n, e, b, nv, named):
  held_by_source(n, e, b, M.Hub{nv}, M.Hub{nv},
    (%Equal.sym(Bool, String.is_empty(nv), False{}, named)
      : {Bool.and(Bool.not(_), String.eq(nv, nv)) == True{} : Bool}
    Eq.string_eq_self(nv)))
