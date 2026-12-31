# proofs of laws/WorkspaceOnePinPerSource.bend
import Base
import ../src/check/eq.bend as Eq
import ../src/lock/plan.bend as P
import ../src/ledger/manifest.bend as M
import ../src/lock/world.bend as W
import ../src/lock/book.bend as Book
import ../src/ez/target.bend as Tgt
import ../src/pkg/path.bend as P0
import ../src/add/world.bend as A
import ../src/ws/workspace.bend as WWorkspace
import ../src/ws/joint.bend as J
import ../src/ws/up.bend as UUp
import ../src/ws/moved.bend as Mv
import ../src/ws/pin.bend as Pin
import ../src/ws/spread.bend as Sp
import ../src/ws/opened.bend as O
import ../laws/WorkspaceOnePinPerSource.bend as Laws
import ../laws/WorkspaceAddMovesMembers.bend as L1
import ./WorkspaceAddMovesMembers.bend as M2
import ./lemmas/PlanEffectFacts.bend as M1

def Laws.combine_needs_pins(root, ms, ev):
  Eq.and.right(J.agree(J.all.deps(root, ms)), J.pins(J.all.deps(root, ms)), M1.join.deps(root, ms, ev))

# ---------------------------------------------------------------------------
# one pin per source

def Laws.up_alone(_world):
  {==}

# a workspace's plan under a plain lock is the planner's, when no line is
# stale
def up_plain_at(
  up: Bool,
  +book: Book.Book,
  +spec: WWorkspace.Spec,
  +fs: List<&2, J.Found>,
  +lock: String,
  +world: W.World,
  ev: {up == False{} : Bool},
  es: {UUp.stale.at(up, lock, world) == "" : String}
) -> {UUp.plan.at(up, UUp.Back{book, spec, fs, lock}, world) == P.plan(world) : P.Plan}:
  match up:
    case True{}:
      Eq.bit.absurd2(&2, {UUp.plan.at(True{}, UUp.Back{book, spec, fs, lock}, world) == P.plan(world) : P.Plan}, ev)
    case False{}:
      %Equal.sym(String, Mv.stale.world(lock, world), "", es)
        : {UUp.plan.plain(String.is_empty(_), _, world) == P.plan(world) : P.Plan}
      {==}

def Laws.up_plain(back, world, ev, es):
  match back:
    case UUp.Alone{}:
      {==}
    case UUp.Back{+book, +spec, +fs, +lock}:
      up_plain_at(W.args.upgrade(world), book, spec, fs, lock, world, ev, es)

def Laws.pin_back(nn, _hh, _ee, url, _rev, _tag, _root, _nar, vend, js, jn, jh, je, ju, jr, jt, jo, jnar, jv, ev):
  Equal.cong(M.Dep, M.Dep, dd => UUp.dep.back.at(M.Dep{nn, _hh, _ee, M.Git{url, _rev, _tag, _root, _nar, vend}}, dd),
    M.find(js, nn), M.Dep{jn, jh, je, M.Git{ju, jr, jt, jo, jnar, jv}}, ev)

def Laws.hub_pin_back(nn, _hh, _ee, _nv, js, jn, jh, je, jv, ev):
  Equal.cong(M.Dep, M.Dep, dd => UUp.dep.back.at(M.Dep{nn, _hh, _ee, M.Hub{_nv}}, dd), M.find(js, nn),
    M.Dep{jn, jh, je, M.Hub{jv}}, ev)

def Laws.tool_pin_back(nn, ee, bb, url, _rev, _tag, _root, _nar, vend, ts, jn, je, jb, ju, jr, jt, jo, jnar, jv, ev):
  Equal.cong(M.Cli, M.Cli,
    dd => UUp.tool.back.at(M.Cli{nn, ee, bb, M.Git{url, _rev, _tag, _root, _nar, vend}}, dd),
    M.tool.find(ts, nn), M.Cli{jn, je, jb, M.Git{ju, jr, jt, jo, jnar, jv}}, ev)

def Laws.ref_unpinned(_nv, _ref):
  {==}

def Laws.ref_takes_tag(_ju, _rev, _ch, _tt, _jo, _jn, _jv):
  {==}

def Laws.ref_takes_rev(_ju, _rev, _jo, _jn, _jv):
  {==}

def Laws.ref_keeps_pin(_ju, _rev, _ch, _tt, _jo, _jn, _jv):
  {==}

def Laws.ref_moves_other(src, _rc, _rt):
  match src:
    case M.Hub{_nv}:
      {==}
    case M.Git{_u, _r, _t, _o, _n, _v}:
      {==}
    case M.Member{_p, _n}:
      {==}

def Laws.add_keeps_one_pin(
  dir,
  olds,
  key,
  oh,
  entry,
  url,
  rev,
  tag,
  root,
  nar,
  vend,
  name,
  nh,
  nu,
  nrev,
  ntag,
  nroot,
  nnar,
  nvend,
  pick,
  same
):
  +own : M.Dep = M.Dep{key, oh, entry, M.Git{url, rev, tag, root, nar, vend}}
  +dep : M.Dep = M.Dep{name, nh, entry, M.Git{nu, nrev, ntag, nroot, nnar, nvend}}
  %Equal.sym(M.Dep, Sp.change(dir, own, Sp.Change{M.Dep{"", "", "", M.Hub{""}}, Sp.Moving{olds, dep}}),
    Sp.repin(dir, own, Sp.Moving{olds, dep}), L1.none_replaced_all_moved(dir, own, olds, dep))
    : {J.pin.same(J.source.at(dir, M.source.dep(_)), M.Git{nu, nrev, ntag, nroot, nnar, nvend}) == True{} : Bool}
  %Equal.sym(M.Dep, Sp.repin(dir, M.Dep{key, oh, entry, M.Git{url, rev, tag, root, nar, vend}},
      Sp.Moving{olds, M.Dep{name, nh, entry, M.Git{nu, nrev, ntag, nroot, nnar, nvend}}}),
    M.Dep{key, nh, entry, M.Git{url, nrev, ntag, nroot, nnar, vend}},
    L1.repin_git(dir, olds, key, oh, entry, url, rev, tag, root, nar, vend, name, nh, nu, nrev, ntag, nroot,
      nnar, nvend, pick, same))
    : {J.pin.same(J.source.at(dir, M.source.dep(_)), M.Git{nu, nrev, ntag, nroot, nnar, nvend}) == True{} : Bool}
  %Equal.sym(Bool, String.eq(nrev, nrev), True{}, Eq.string_eq_self(nrev))
    : {Bool.and(_, String.eq(ntag, ntag)) == True{} : Bool}
  Eq.string_eq_self(ntag)

def Laws.ref_named_free(pins, dir, home, target, ref, ev):
  Equal.cong(Bool, String,
    bb => Bool.pick(String, bb, ref, Pin.ref.place(Tgt.classify(target), pins, dir, home, ref)),
    Tgt.aim.named(Tgt.aim(target)), True{}, ev)

# a ref given is kept whatever a source's pin says
law place_given:
  for place: Tgt.Place
  for +pins: List<&2, M.Dep>
  for +dir: String
  for +home: String
  for +ref: String
  for e: {String.is_empty(ref) == False{} : Bool}
  {Pin.ref.place(place, pins, dir, home, ref) == ref : String}

# and so the pin of one source
law at_given:
  for src: M.Source
  for +ref: String
  for +e: {String.is_empty(ref) == False{} : Bool}
  {Pin.ref.at(src, ref) == ref : String}

def at_given(src, ref, e):
  match src:
    case M.Hub{_nv}:
      {==}
    case M.Git{_u, _rev, _tag, _o, _n, _v}:
      %Equal.sym(Bool, String.is_empty(ref), False{}, e)
        : {Bool.pick(String, _, Pin.held(_rev, _tag), ref) == ref : String}
      {==}
    case M.Member{_p, _n}:
      {==}

def place_given(place, pins, dir, home, ref, e):
  match place:
    case Tgt.Bad{_why}:
      {==}
    case Tgt.Local{_path}:
      at_given(J.pin.of(pins, P0.anchor(dir, A.url.of(Tgt.Local{_path}, home))), ref, e)
    case Tgt.Remote{_url, _slug}:
      at_given(J.pin.of(pins, P0.anchor(dir, A.url.of(Tgt.Remote{_url, _slug}, home))), ref, e)

# the ref a name or a ref given goes on with, whatever the pins are: `named`
# and `empty` are whether the target is a hub name and no ref was given
law ref_open.at:
  for named: Bool
  for empty: Bool
  for +pins: List<&2, M.Dep>
  for +dir: String
  for +home: String
  for +target: String
  for +ref: String
  for +en: {Tgt.aim.named(Tgt.aim(target)) == named : Bool}
  for +ee: {String.is_empty(ref) == empty : Bool}
  {O.ref.open(Bool.or(named, Bool.not(empty)), dir, home, target, ref, _u => pins)
    == Pin.ref(pins, dir, home, target, ref) : String}

def ref_open.at(named, empty, pins, dir, home, target, ref, en, ee):
  match named:
    case True{}:
      Equal.sym(String, Pin.ref(pins, dir, home, target, ref), ref,
        Laws.ref_named_free(pins, dir, home, target, ref, en))
    case False{}:
      match empty:
        case True{}:
          {==}
        case False{}:
          %Equal.sym(Bool, Tgt.aim.named(Tgt.aim(target)), False{}, en)
            : {ref == Bool.pick(String, _, ref, Pin.ref.place(Tgt.classify(target), pins, dir, home, ref)) : String}
          Equal.sym(String, Pin.ref.place(Tgt.classify(target), pins, dir, home, ref), ref,
            place_given(Tgt.classify(target), pins, dir, home, ref, ee))

# so not making the joint ledger for them changes nothing
law ref_open:
  for +pins: List<&2, M.Dep>
  for +dir: String
  for +home: String
  for +target: String
  for +ref: String
  {O.ref.open(O.ref.plain(target, ref), dir, home, target, ref, _u => pins)
    == Pin.ref(pins, dir, home, target, ref) : String}

def ref_open(pins, dir, home, target, ref):
  ref_open.at(Tgt.aim.named(Tgt.aim(target)), String.is_empty(ref), pins, dir, home, target, ref, {==}, {==})

def Laws.ref_from_workspace(
  _at,
  rel,
  book,
  found,
  listing,
  _lock,
  name,
  entry,
  bin,
  hub,
  pubas,
  pubver,
  ds,
  ts,
  home,
  target,
  ref,
  joint
):
  Equal.trans(String, O.ref.open(O.ref.plain(target, ref), WWorkspace.segs.text(rel), home, target, ref,
      _u => O.joint.deps(J.joint(book, found, J.files(listing)))),
    Pin.ref(O.joint.deps(J.joint(book, found, J.files(listing))), WWorkspace.segs.text(rel), home, target, ref),
    Pin.ref(ds, WWorkspace.segs.text(rel), home, target, ref),
    ref_open(O.joint.deps(J.joint(book, found, J.files(listing))), WWorkspace.segs.text(rel), home, target, ref),
    Equal.cong(J.Joint, String, jj => Pin.ref(O.joint.deps(jj), WWorkspace.segs.text(rel), home, target, ref),
      J.joint(book, found, J.files(listing)), J.Joint{M.Manifest{name, entry, bin, hub, pubas, pubver, ds, ts}},
      joint))

def Laws.ref_alone(_home, _target, _ref):
  {==}
