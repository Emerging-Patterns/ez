# proofs of laws/BareNameAddsNewest.bend
import Base
import ezjson@1.5.0.0/main.bend as Json
import ezjson@1.5.0.0/src/value.bend as Value
import ../src/add/hub.bend as H
import ../src/add/newest.bend as N
import ../src/hub/newest.bend as New
import ../src/add/world.bend as A
import ../src/check/eq.bend as Eq
import ../src/ez/target.bend as Tgt
import ../src/ledger/manifest.bend as M
import ../src/lock/world.bend as W
import ../laws/BareNameAddsNewest.bend as Laws

def Laws.other_target_kept(here, member, pins, w, n):
  %Equal.sym(Bool, N.bare(A.target(w)), False{}, n)
    : {N.step.at(Bool.and(_, Bool.not(here)), member, pins, w) == N.Go{A.target(w)} : N.Step}
  {==}

# LAW: a word that is where ez runs is never read as a name
law here_kept:
  for name: Bool
  for member: Bool
  for +pins: List<&2, M.Dep>
  for +w: A.World
  {N.step.at(Bool.and(name, False{}), member, pins, w) == N.Go{A.target(w)} : N.Step}

def here_kept(name, member, pins, w):
  match name:
    case True{}:
      {==}
    case False{}:
      {==}

def Laws.path_here_kept(member, pins, w):
  here_kept(N.bare(A.target(w)), member, pins, w)

# LAW: a name the ledger takes comes to whether it is a member
law name_steps:
  for +member: Bool
  for +pins: List<&2, M.Dep>
  for +w: A.World
  for +m: M.Manifest
  for n: {N.bare(A.target(w)) == True{} : Bool}
  for r: {A.read(w) == M.Good{m} : M.Read}
  {N.step(False{}, member, pins, w)
    == N.step.early(String.is_empty(H.early(w)), H.early(w), member, pins, w) : N.Step}

def name_steps(member, pins, w, m, n, r):
  %Equal.sym(Bool, N.bare(A.target(w)), True{}, n)
    : {N.step.at(Bool.and(_, True{}), member, pins, w)
      == N.step.early(String.is_empty(H.early(w)), H.early(w), member, pins, w) : N.Step}
  %Equal.sym(M.Read, A.read(w), M.Good{m}, r)
    : {N.step.read(_, member, pins, w)
      == N.step.early(String.is_empty(H.early(w)), H.early(w), member, pins, w) : N.Step}
  {==}

# LAW: and one that is none, to whose version it takes
law name_versions:
  for +pins: List<&2, M.Dep>
  for +w: A.World
  for +m: M.Manifest
  for n: {N.bare(A.target(w)) == True{} : Bool}
  for r: {A.read(w) == M.Good{m} : M.Read}
  for e: {H.early(w) == "" : String}
  {N.step(False{}, False{}, pins, w) == N.step.member(False{}, pins, w) : N.Step}

def name_versions(pins, w, m, n, r, e):
  Equal.trans(N.Step, N.step(False{}, False{}, pins, w),
    N.step.early(String.is_empty(H.early(w)), H.early(w), False{}, pins, w),
    N.step.member(False{}, pins, w),
    name_steps(False{}, pins, w, m, n, r),
    Equal.cong(String, N.Step, x => N.step.early(String.is_empty(x), x, False{}, pins, w),
      H.early(w), "", e))

# LAW: whether anything is asked, from whether each side records the name
law version_asked:
  for none: Bool
  for own: Bool
  for +nv: String
  for +w: A.World
  for e: {Bool.or(none, Bool.not(own)) == True{} : Bool}
  {N.step.version(Bool.or(none, Bool.not(own)), nv, w) == N.Ask{[W.Name{A.target(w), A.hub(w)}]} : N.Step}

def version_asked(none, own, nv, w, e):
  %Equal.sym(Bool, Bool.or(none, Bool.not(own)), True{}, e)
    : {N.step.version(_, nv, w) == N.Ask{[W.Name{A.target(w), A.hub(w)}]} : N.Step}
  {==}

def Laws.newest_asked(pins, w, m, n, r, e, h):
  Equal.trans(N.Step, N.step(False{}, False{}, pins, w), N.step.member(False{}, pins, w),
    N.Ask{[W.Name{A.target(w), A.hub(w)}]},
    name_versions(pins, w, m, n, r, e),
    version_asked(String.is_empty(N.held(pins, A.target(w))),
      String.is_empty(N.held(A.deps(w), A.target(w))), N.held(pins, A.target(w)), w,
      Equal.cong(String, Bool, x => Bool.or(String.is_empty(x),
          Bool.not(String.is_empty(N.held(A.deps(w), A.target(w))))),
        N.held(pins, A.target(w)), "", h)))

# LAW: true on the right is true
law or_right:
  for a: Bool
  {Bool.or(a, True{}) == True{} : Bool}

def or_right(a):
  match a:
    case True{}:
      {==}
    case False{}:
      {==}

def Laws.recorded_moves(pins, w, m, n, r, e, o):
  Equal.trans(N.Step, N.step(False{}, False{}, pins, w), N.step.member(False{}, pins, w),
    N.Ask{[W.Name{A.target(w), A.hub(w)}]},
    name_versions(pins, w, m, n, r, e),
    version_asked(String.is_empty(N.held(pins, A.target(w))),
      String.is_empty(N.held(A.deps(w), A.target(w))), N.held(pins, A.target(w)), w,
      Equal.trans(Bool,
        Bool.or(String.is_empty(N.held(pins, A.target(w))),
          Bool.not(String.is_empty(N.held(A.deps(w), A.target(w))))),
        Bool.or(String.is_empty(N.held(pins, A.target(w))), True{}), True{},
        Equal.cong(Bool, Bool, x => Bool.or(String.is_empty(N.held(pins, A.target(w))), Bool.not(x)),
          String.is_empty(N.held(A.deps(w), A.target(w))), False{}, o),
        or_right(String.is_empty(N.held(pins, A.target(w)))))))

# LAW: a version recorded elsewhere, and not here, is the one gone on with
law taken:
  for +nv: String
  for none: Bool
  for +own: String
  for +w: A.World
  for h: {none == False{} : Bool}
  for o: {own == "" : String}
  for v: {Tgt.aim.named(Tgt.aim(nv)) == True{} : Bool}
  {N.step.version(Bool.or(none, Bool.not(String.is_empty(own))), nv, w) == N.Go{nv} : N.Step}

def taken(nv, none, own, w, h, o, v):
  %Equal.sym(Bool, none, False{}, h)
    : {N.step.version(Bool.or(_, Bool.not(String.is_empty(own))), nv, w) == N.Go{nv} : N.Step}
  %Equal.sym(String, own, "", o)
    : {N.step.version(Bool.not(String.is_empty(_)), nv, w) == N.Go{nv} : N.Step}
  %Equal.sym(Bool, Tgt.aim.named(Tgt.aim(nv)), True{}, v)
    : {N.go(_, nv, "ez: an ez.toml in this workspace has " ++ nv ++ ", which is no <name>@<version>")
      == N.Go{nv} : N.Step}
  {==}

def Laws.workspace_version_taken(pins, w, m, n, r, e, o, h, v):
  +nv = N.held(pins, A.target(w))
  Equal.trans(N.Step, N.step(False{}, False{}, pins, w), N.step.member(False{}, pins, w), N.Go{nv},
    name_versions(pins, w, m, n, r, e),
    taken(nv, String.is_empty(nv), N.held(A.deps(w), A.target(w)), w, h, o, v))

# LAW: a member's name is refused, whether or not the ledger refuses first
law member_stops:
  for ok: Bool
  for +why: String
  for +pins: List<&2, M.Dep>
  for +w: A.World
  {Laws.stops(N.step.early(ok, why, True{}, pins, w)) == True{} : Bool}

def member_stops(ok, why, pins, w):
  match ok:
    case True{}:
      {==}
    case False{}:
      {==}

def Laws.member_refused(pins, w, m, n, r):
  %Equal.sym(N.Step, N.step(False{}, True{}, pins, w),
      N.step.early(String.is_empty(H.early(w)), H.early(w), True{}, pins, w),
      name_steps(True{}, pins, w, m, n, r))
    : {Laws.stops(_) == True{} : Bool}
  member_stops(String.is_empty(H.early(w)), H.early(w), pins, w)

def Laws.latest_taken(name, hub, val, ver, l, v):
  %Equal.sym(Maybe<&2, String>, Json.as_str(Json.get(Json.get(val, "latest"), "version")), Some{ver}, l)
    : {N.go(Tgt.aim.named(Tgt.aim(name ++ "@" ++ New.text.of(_))), name ++ "@" ++ New.text.of(_),
        "ez: the hub at " ++ hub ++ " did not say which version of " ++ name ++ " is the newest")
      == N.Go{name ++ "@" ++ ver} : N.Step}
  %Equal.sym(Bool, Tgt.aim.named(Tgt.aim(name ++ "@" ++ ver)), True{}, v)
    : {N.go(_, name ++ "@" ++ ver,
        "ez: the hub at " ++ hub ++ " did not say which version of " ++ name ++ " is the newest")
      == N.Go{name ++ "@" ++ ver} : N.Step}
  {==}

# LAW: a target gone on with after a check passed the check
law go_checked:
  for +nv: String
  for +why: String
  for b: Bool
  for +e: {Tgt.aim.named(Tgt.aim(nv)) == b : Bool}
  {Laws.strays(N.go(b, nv, why)) == False{} : Bool}

def go_checked(nv, why, b, e):
  match b:
    case True{}:
      %Equal.sym(Bool, Tgt.aim.named(Tgt.aim(nv)), True{}, e)
        : {Bool.not(_) == False{} : Bool}
      {==}
    case False{}:
      {==}

# LAW: whatever the answer read as
law said_checked:
  for got: Maybe<&2, Value.Json>
  for +name: String
  for +hub: String
  {Laws.strays(N.said(got, name, hub)) == False{} : Bool}

def said_checked(got, name, hub):
  match got:
    case None{}:
      {==}
    case Some{+val}:
      +nv = name ++ "@" ++ New.version(val)
      go_checked(nv,
        "ez: the hub at " ++ hub ++ " did not say which version of " ++ name ++ " is the newest",
        Tgt.aim.named(Tgt.aim(nv)), {==})

# LAW: and whatever it was
law heard_checked:
  for got: Maybe<&2, W.Answer>
  for +name: String
  for +hub: String
  {Laws.strays(N.next.of(got, name, hub)) == False{} : Bool}

def heard_checked(got, name, hub):
  match got:
    case None{}:
      {==}
    case Some{answer}:
      match answer:
        case W.Said{+text}:
          said_checked(Json.parse(text), name, hub)
        case W.Miss{+_why}:
          {==}
        case W.Got{_how, _manifest, _ss}:
          {==}
        case W.Locked{_text}:
          {==}

def Laws.answer_never_strays(rs, w):
  heard_checked(H.heard(rs, A.target(w)), A.target(w), A.hub(w))

def Laws.aimed_only_retargets(w, _t):
  match w:
    case A.World{given, _here, _home, _ledger, _ignore, _replies, _hubs}:
      match given:
        case A.Args{_target, _ref, _entry, _rename, _own}:
          {==}

# one step, whichever way the name was told
law step_on:
  for name: Bool
  for +member: Bool
  for +pins: List<&2, M.Dep>
  for +world: A.World
  {N.step.on(name, _m => member, _p => pins, world) == N.step.at(name, member, pins, world) : N.Step}

def step_on(name, _member, _pins, _world):
  match name:
    case True{}:
      {==}
    case False{}:
      {==}

def Laws.step_when(here, member, pins, world):
  step_on(Bool.and(N.bare(A.target(world)), Bool.not(here)), member, pins, world)
