# proofs of laws/MembersComeAlong.bend
import Base
import ../src/check/eq.bend as Eq
import ../src/check/str.bend as Str
import ../src/add/package.bend as Pk
import ../src/add/plan.bend as AP
import ../src/ledger/manifest.bend as M
import ../src/ledger/render.bend as Rend
import ../src/lock/along.bend as Al
import ../src/lock/asks.bend as Asks
import ../src/lock/book.bend as Book
import ../src/lock/lock.bend as L
import ../src/lock/plan.bend as P
import ../src/lock/up.bend as Up
import ../src/lock/world.bend as W
import ../src/pkg/pkg.bend as K
import ../src/relock/relock.bend as R
import ../src/remove/plan.bend as RP
import ../src/remove/relock.bend as RR
import ../src/ledger/upgrade.bend as Upg
import ../src/ws/joint.bend as J
import ../src/ws/moved.bend as Mv
import ../src/ws/relock.bend as Rel
import ../src/ws/rounds.bend as Rd
import ../src/ws/up.bend as U
import ../src/ws/workspace.bend as Ws
import ../laws/MembersComeAlong.bend as Laws
import ../laws/WrittenLedgerReadsBack.bend as Back
import ../laws/defs/LedgerReadsBackPremise.bend as RB
import ../laws/defs/LockInputs.bend as D1
import ../laws/defs/SectionsGivenOnce.bend as D3
import ./WrittenLedgerReadsBack.bend as PWrittenLedgerReadsBack
import ./AddRoundsPlanOnce.bend as Rounds
import ./WorkspaceUpgradeWritesJointLock.bend as Joint
import ./lemmas/PlanEffectFacts.bend as M2

# ---------------------------------------------------------------------------
# what is looked at is what the laws say

# LAW: an `or` holds when its right side does
law or_right:
  for left: Bool
  for right: Bool
  for e: {right == True{} : Bool}
  {Bool.or(left, right) == True{} : Bool}

def or_right(left, _right, e):
  match left:
    case True{}:
      {==}
    case False{}:
      e

# LAW: and when its left side does
law or_left:
  for left: Bool
  for +right: Bool
  for e: {left == True{} : Bool}
  {Bool.or(left, right) == True{} : Bool}

def or_left(left, right, e):
  %Equal.sym(Bool, left, True{}, e) : {Bool.or(_, right) == True{} : Bool}
  {==}

# LAW: the hash the planner looks for among dependencies is one recorded
law holds_same:
  for ds: List<&2, M.Dep>
  for +hash: String
  {Al.holds(ds, hash) == Laws.recorded(ds, hash) : Bool}

def holds_same(ds, hash):
  match ds:
    case []:
      {==}
    case +hd <> +tl:
      Equal.cong(Bool, Bool, b => Bool.or(String.eq(M.dep.hash(hd), hash), b), Al.holds(tl, hash),
        Laws.recorded(tl, hash), holds_same(tl, hash))

# LAW: and the commit it looks for one of theirs
law same_same:
  for one: M.Source
  for other: M.Source
  {Al.same(one, other) == Laws.one.commit(one, other) : Bool}

def same_same(one, other):
  match one other:
    case M.Git{_url, _rev, _tag, _root, _nar, _vend} M.Git{_ourl, _orev, _otag, _oroot, _onar, _ovend}:
      {==}
    case M.Git{_url, _rev, _tag, _root, _nar, _vend} M.Hub{_named}:
      {==}
    case M.Git{_url, _rev, _tag, _root, _nar, _vend} M.Member{_path, _named}:
      {==}
    case M.Hub{_named} _:
      {==}
    case M.Member{_path, _named} _:
      {==}

# LAW: so it finds the ones that are there
law beside_same:
  for ds: List<&2, M.Dep>
  for +src: M.Source
  {Al.beside(ds, src) == Laws.has.commit(ds, src) : Bool}

def beside_same(ds, src):
  match ds:
    case []:
      {==}
    case +hd <> +tl:
      %Equal.sym(Bool, Al.same(M.source.dep(hd), src), Laws.one.commit(M.source.dep(hd), src),
        same_same(M.source.dep(hd), src))
        : {Bool.or(_, Al.beside(tl, src)) == Bool.or(Laws.one.commit(M.source.dep(hd), src), Laws.has.commit(tl, src))
          : Bool}
      Equal.cong(Bool, Bool, b => Bool.or(Laws.one.commit(M.source.dep(hd), src), b), Al.beside(tl, src),
        Laws.has.commit(tl, src), beside_same(tl, src))

# ---------------------------------------------------------------------------
# which packages come along

# whether a package is taken in front of these
def takes(+rest: List<&2, Al.Came>, +dep: M.Dep, +ds: List<&2, M.Dep>) -> Bool:
  Bool.and(Al.fits(ds, dep), Bool.not(Al.holds(Al.deps(rest), M.dep.hash(dep))))

# LAW: a package taken is of the commit of a dependency
law taken_commit:
  for hit: Bool
  for +dep: M.Dep
  for +laid: List<&2, Up.Laid>
  for +rest: List<&2, Al.Came>
  for +ds: List<&2, M.Dep>
  for e: {takes(rest, dep, ds) == hit : Bool}
  for +ih: {Laws.all.of.commits(Al.deps(rest), ds) == True{} : Bool}
  {Laws.all.of.commits(Al.deps(Al.taken.put(hit, Al.Came{dep, laid}, rest)), ds) == True{} : Bool}

def taken_commit(hit, dep, _laid, rest, ds, e, ih):
  match hit:
    case True{}:
      +fit = Eq.and.left(Al.fits(ds, dep), Bool.not(Al.holds(Al.deps(rest), M.dep.hash(dep))), e)
      Str.and_true(Laws.has.commit(ds, M.source.dep(dep)), Laws.all.of.commits(Al.deps(rest), ds),
        (%beside_same(ds, M.source.dep(dep)) : {_ == True{} : Bool}
        Eq.and.right(Bool.not(Al.holds(ds, M.dep.hash(dep))), Al.beside(ds, M.source.dep(dep)), fit)), ih)
    case False{}:
      ih

def Laws.of_a_dependencys_commit(pool, ds):
  match pool:
    case []:
      {==}
    case Al.Came{+dep, +laid} <> +tl:
      +rest = Al.taken(tl, ds)
      taken_commit(takes(rest, dep, ds), dep, laid, rest, ds, {==}, Laws.of_a_dependencys_commit(tl, ds))

# LAW: and new to the ledger
law taken_new:
  for hit: Bool
  for +dep: M.Dep
  for +laid: List<&2, Up.Laid>
  for +rest: List<&2, Al.Came>
  for +ds: List<&2, M.Dep>
  for e: {takes(rest, dep, ds) == hit : Bool}
  for +ih: {Laws.all.new(Al.deps(rest), ds) == True{} : Bool}
  {Laws.all.new(Al.deps(Al.taken.put(hit, Al.Came{dep, laid}, rest)), ds) == True{} : Bool}

def taken_new(hit, dep, _laid, rest, ds, e, ih):
  match hit:
    case True{}:
      +fit = Eq.and.left(Al.fits(ds, dep), Bool.not(Al.holds(Al.deps(rest), M.dep.hash(dep))), e)
      Str.and_true(Bool.not(Laws.recorded(ds, M.dep.hash(dep))), Laws.all.new(Al.deps(rest), ds),
        (%holds_same(ds, M.dep.hash(dep)) : {Bool.not(_) == True{} : Bool}
        Eq.and.left(Bool.not(Al.holds(ds, M.dep.hash(dep))), Al.beside(ds, M.source.dep(dep)), fit)), ih)
    case False{}:
      ih

def Laws.none_recorded_twice(pool, ds):
  match pool:
    case []:
      {==}
    case Al.Came{+dep, +laid} <> +tl:
      +rest = Al.taken(tl, ds)
      taken_new(takes(rest, dep, ds), dep, laid, rest, ds, {==}, Laws.none_recorded_twice(tl, ds))

# LAW: and to the packages after it
law taken_once:
  for hit: Bool
  for +dep: M.Dep
  for +laid: List<&2, Up.Laid>
  for +rest: List<&2, Al.Came>
  for +ds: List<&2, M.Dep>
  for e: {takes(rest, dep, ds) == hit : Bool}
  for +ih: {Laws.all.once(Al.deps(rest)) == True{} : Bool}
  {Laws.all.once(Al.deps(Al.taken.put(hit, Al.Came{dep, laid}, rest))) == True{} : Bool}

def taken_once(hit, dep, _laid, rest, ds, e, ih):
  match hit:
    case True{}:
      Str.and_true(Bool.not(Laws.recorded(Al.deps(rest), M.dep.hash(dep))), Laws.all.once(Al.deps(rest)),
        (%holds_same(Al.deps(rest), M.dep.hash(dep)) : {Bool.not(_) == True{} : Bool}
        Eq.and.right(Al.fits(ds, dep), Bool.not(Al.holds(Al.deps(rest), M.dep.hash(dep))), e)), ih)
    case False{}:
      ih

def Laws.each_once(pool, ds):
  match pool:
    case []:
      {==}
    case Al.Came{+dep, +laid} <> +tl:
      +rest = Al.taken(tl, ds)
      taken_once(takes(rest, dep, ds), dep, laid, rest, ds, {==}, Laws.each_once(tl, ds))

# LAW: what is taken has the hashes of what it was taken from
law taken_among:
  for hit: Bool
  for +one: M.Dep
  for +laid: List<&2, Up.Laid>
  for +rest: List<&2, Al.Came>
  for +gs: List<&2, String>
  for +has: {L.seen.holds(gs, M.dep.hash(one)) == True{} : Bool}
  for +ih: {Laws.all.among(Al.deps(rest), gs) == True{} : Bool}
  {Laws.all.among(Al.deps(Al.taken.put(hit, Al.Came{one, laid}, rest)), gs) == True{} : Bool}

def taken_among(hit, one, _laid, rest, gs, has, ih):
  match hit:
    case True{}:
      Str.and_true(L.seen.holds(gs, M.dep.hash(one)), Laws.all.among(Al.deps(rest), gs), has, ih)
    case False{}:
      ih

# LAW: which are among the missing ones when it is picked for them
law picked_among:
  for hit: Bool
  for +dep: M.Dep
  for +laid: List<&2, Up.Laid>
  for +rest: List<&2, Al.Came>
  for +gs: List<&2, String>
  for +ds: List<&2, M.Dep>
  for e: {L.seen.holds(gs, M.dep.hash(dep)) == hit : Bool}
  for +ih: {Laws.all.among(Al.deps(Al.taken(rest, ds)), gs) == True{} : Bool}
  {Laws.all.among(Al.deps(Al.taken(Al.taken.put(hit, Al.Came{dep, laid}, rest), ds)), gs) == True{} : Bool}

def picked_among(hit, dep, laid, rest, gs, ds, e, ih):
  match hit:
    case True{}:
      +left = Al.taken(rest, ds)
      taken_among(takes(left, dep, ds), dep, laid, left, gs, e, ih)
    case False{}:
      ih

def Laws.only_the_missing(pool, gs, ds):
  match pool:
    case []:
      {==}
    case Al.Came{+dep, +laid} <> +tl:
      picked_among(L.seen.holds(gs, M.dep.hash(dep)), dep, laid, Al.picked(tl, gs), gs, ds, {==},
        Laws.only_the_missing(tl, gs, ds))

# LAW: what is taken after a package is taken with it
law taken_keeps:
  for hit: Bool
  for +one: Al.Came
  for +rest: List<&2, Al.Came>
  for +hash: String
  for e: {Laws.recorded(Al.deps(rest), hash) == True{} : Bool}
  {Laws.recorded(Al.deps(Al.taken.put(hit, one, rest)), hash) == True{} : Bool}

def taken_keeps(hit, one, rest, hash, e):
  match hit:
    case True{}:
      match one:
        case Al.Came{+dep, _laid}:
          or_right(String.eq(M.dep.hash(dep), hash), Laws.recorded(Al.deps(rest), hash), e)
    case False{}:
      e

# LAW: a package that fits is taken, unless one with its hash is there
law fitting_taken:
  for there: Bool
  for +dep: M.Dep
  for +laid: List<&2, Up.Laid>
  for +rest: List<&2, Al.Came>
  for +ds: List<&2, M.Dep>
  for +e: {Al.holds(Al.deps(rest), M.dep.hash(dep)) == there : Bool}
  for +fit: {Al.fits(ds, dep) == True{} : Bool}
  {Laws.recorded(Al.deps(Al.taken.put(takes(rest, dep, ds), Al.Came{dep, laid}, rest)), M.dep.hash(dep)) == True{}
    : Bool}

def fitting_taken(there, dep, laid, rest, ds, e, fit):
  match there:
    case True{}:
      taken_keeps(takes(rest, dep, ds), Al.Came{dep, laid}, rest, M.dep.hash(dep),
        (%holds_same(Al.deps(rest), M.dep.hash(dep)) : {_ == True{} : Bool}
        e))
    case False{}:
      %Equal.sym(Bool, Al.fits(ds, dep), True{}, fit)
        : {Laws.recorded(Al.deps(Al.taken.put(Bool.and(_, Bool.not(Al.holds(Al.deps(rest), M.dep.hash(dep)))),
          Al.Came{dep, laid}, rest)), M.dep.hash(dep)) == True{} : Bool}
      %Equal.sym(Bool, Al.holds(Al.deps(rest), M.dep.hash(dep)), False{}, e)
        : {Laws.recorded(Al.deps(Al.taken.put(Bool.not(_), Al.Came{dep, laid}, rest)), M.dep.hash(dep)) == True{}
          : Bool}
      or_left(String.eq(M.dep.hash(dep), M.dep.hash(dep)), Laws.recorded(Al.deps(rest), M.dep.hash(dep)),
        Eq.string_eq_self(M.dep.hash(dep)))

# LAW: it fits when a dependency is of its commit and none records it
law fits_when:
  for +dep: M.Dep
  for +ds: List<&2, M.Dep>
  for new: {Laws.recorded(ds, M.dep.hash(dep)) == False{} : Bool}
  for commit: {Laws.has.commit(ds, M.source.dep(dep)) == True{} : Bool}
  {Al.fits(ds, dep) == True{} : Bool}

def fits_when(dep, ds, new, commit):
  %Equal.sym(Bool, Al.holds(ds, M.dep.hash(dep)), Laws.recorded(ds, M.dep.hash(dep)),
    holds_same(ds, M.dep.hash(dep)))
    : {Bool.and(Bool.not(_), Al.beside(ds, M.source.dep(dep))) == True{} : Bool}
  %Equal.sym(Bool, Laws.recorded(ds, M.dep.hash(dep)), False{}, new)
    : {Bool.and(Bool.not(_), Al.beside(ds, M.source.dep(dep))) == True{} : Bool}
  %Equal.sym(Bool, Al.beside(ds, M.source.dep(dep)), Laws.has.commit(ds, M.source.dep(dep)),
    beside_same(ds, M.source.dep(dep))) : {_ == True{} : Bool}
  commit

# LAW: a package that fits comes along, whatever is before it
law reached_taken:
  for hit: Bool
  for +one: M.Dep
  for +laid: List<&2, Up.Laid>
  for +rest: List<&2, Al.Came>
  for +ds: List<&2, M.Dep>
  for +hash: String
  for ih: {Laws.recorded(Al.deps(Al.taken(rest, ds)), hash) == True{} : Bool}
  {Laws.recorded(Al.deps(Al.taken(Al.taken.put(hit, Al.Came{one, laid}, rest), ds)), hash) == True{} : Bool}

def reached_taken(hit, one, laid, rest, ds, hash, ih):
  match hit:
    case True{}:
      +left = Al.taken(rest, ds)
      taken_keeps(takes(left, one, ds), Al.Came{one, laid}, left, hash, ih)
    case False{}:
      ih

def Laws.every_missing_one(xs, dep, laid, ys, gs, ds, missing, new, commit):
  match xs:
    case []:
      +left = Al.taken(Al.picked(ys, gs), ds)
      %Equal.sym(Bool, L.seen.holds(gs, M.dep.hash(dep)), True{}, missing)
        : {Laws.recorded(Al.deps(Al.taken(Al.taken.put(_, Al.Came{dep, laid}, Al.picked(ys, gs)), ds)),
          M.dep.hash(dep)) == True{} : Bool}
      fitting_taken(Al.holds(Al.deps(left), M.dep.hash(dep)), dep, laid, left, ds, {==},
        fits_when(dep, ds, new, commit))
    case Al.Came{+one, +had} <> +tl:
      reached_taken(L.seen.holds(gs, M.dep.hash(one)), one, had,
        Al.picked(List.append(&2, Al.Came, tl, Al.Came{dep, laid} <> ys), gs), ds, M.dep.hash(dep),
        Laws.every_missing_one(tl, dep, laid, ys, gs, ds, missing, new, commit))

# LAW: a hash is in two lists of hashes when it is in one of them
law holds_append:
  for xs: List<&2, String>
  for +ys: List<&2, String>
  for +hash: String
  {L.seen.holds(List.append(&2, String, xs, ys), hash) == Bool.or(L.seen.holds(xs, hash), L.seen.holds(ys, hash))
    : Bool}

# LAW: whatever the first of them is
law holds_append.step:
  for hit: Bool
  for +tl: List<&2, String>
  for +ys: List<&2, String>
  for +hash: String
  for ih: {L.seen.holds(List.append(&2, String, tl, ys), hash)
    == Bool.or(L.seen.holds(tl, hash), L.seen.holds(ys, hash)) : Bool}
  {L.any.step(hit, _u => L.seen.holds(List.append(&2, String, tl, ys), hash))
    == Bool.or(L.any.step(hit, _u => L.seen.holds(tl, hash)), L.seen.holds(ys, hash)) : Bool}

def holds_append.step(hit, _tl, _ys, _hash, ih):
  match hit:
    case True{}:
      {==}
    case False{}:
      ih

def holds_append(xs, ys, hash):
  match xs:
    case []:
      {==}
    case +hd <> +tl:
      holds_append.step(String.eq(hd, hash), tl, ys, hash, holds_append(tl, ys, hash))

# LAW: a list of one hash holds that one
law holds_one:
  for hit: Bool
  {L.any.step(hit, _u => False{}) == hit : Bool}

def holds_one(hit):
  match hit:
    case True{}:
      {==}
    case False{}:
      {==}

# LAW: a reply says a hash is missing when it says the hub does not serve it
law gone_one:
  for ask: W.Ask
  for answer: W.Answer
  for +hash: String
  {L.seen.holds(Al.gone.one(ask, answer), hash) == Laws.is.unserved(ask, answer, hash) : Bool}

def gone_one(ask, answer, hash):
  match ask:
    case W.Pkg{+had, src, _hub}:
      match src:
        case L.Hub{}:
          match answer:
            case W.Miss{_why}:
              holds_one(String.eq(had, hash))
            case W.Got{_how, _manifest, _ss}:
              {==}
            case W.Said{_text}:
              {==}
            case W.Locked{_text}:
              {==}
        case L.Git{_url, _rev, _entry, _root, _nar, _tag}:
          {==}
        case L.Member{_path, _entry}:
          {==}
    case W.Name{_nv, _hub}:
      {==}
    case W.Lock{}:
      {==}

def Laws.missing_is_unserved(rs, hash):
  match rs:
    case []:
      {==}
    case W.Reply{+ask, +answer} <> +tl:
      %Equal.sym(Bool, L.seen.holds(List.append(&2, String, Al.gone.one(ask, answer), Al.gone(tl)), hash),
        Bool.or(L.seen.holds(Al.gone.one(ask, answer), hash), L.seen.holds(Al.gone(tl), hash)),
        holds_append(Al.gone.one(ask, answer), Al.gone(tl), hash))
        : {_ == Bool.or(Laws.is.unserved(ask, answer, hash), Laws.unserved(tl, hash)) : Bool}
      %Equal.sym(Bool, L.seen.holds(Al.gone.one(ask, answer), hash), Laws.is.unserved(ask, answer, hash),
        gone_one(ask, answer, hash))
        : {Bool.or(_, L.seen.holds(Al.gone(tl), hash)) == Bool.or(Laws.is.unserved(ask, answer, hash),
          Laws.unserved(tl, hash)) : Bool}
      Equal.cong(Bool, Bool, b => Bool.or(Laws.is.unserved(ask, answer, hash), b), L.seen.holds(Al.gone(tl), hash),
        Laws.unserved(tl, hash), Laws.missing_is_unserved(tl, hash))

# LAW: a hash recorded in the first of two lists is in both
law recorded_left:
  for xs: List<&2, Al.Came>
  for +ys: List<&2, Al.Came>
  for +hash: String
  for +e: {Laws.recorded(Al.deps(xs), hash) == True{} : Bool}
  {Laws.recorded(Al.deps(List.append(&2, Al.Came, xs, ys)), hash) == True{} : Bool}

# LAW: whether the first one has it or not
law recorded_left.step:
  for hit: Bool
  for left: Bool
  for right: Bool
  for ih: {left == True{} : Bool} -> {right == True{} : Bool}
  for e: {Bool.or(hit, left) == True{} : Bool}
  {Bool.or(hit, right) == True{} : Bool}

def recorded_left.step(hit, _left, _right, ih, e):
  match hit:
    case True{}:
      {==}
    case False{}:
      ih(e)

def recorded_left(xs, ys, hash, e):
  match xs:
    case []:
      Eq.bit.absurd(&2, {Laws.recorded(Al.deps(ys), hash) == True{} : Bool}, e)
    case Al.Came{+dep, _laid} <> +tl:
      recorded_left.step(String.eq(M.dep.hash(dep), hash), Laws.recorded(Al.deps(tl), hash),
        Laws.recorded(Al.deps(List.append(&2, Al.Came, tl, ys)), hash), ih => recorded_left(tl, ys, hash, ih), e)

# LAW: and one in the second is too
law recorded_right:
  for xs: List<&2, Al.Came>
  for +ys: List<&2, Al.Came>
  for +hash: String
  for +e: {Laws.recorded(Al.deps(ys), hash) == True{} : Bool}
  {Laws.recorded(Al.deps(List.append(&2, Al.Came, xs, ys)), hash) == True{} : Bool}

def recorded_right(xs, ys, hash, e):
  match xs:
    case []:
      e
    case Al.Came{+dep, _laid} <> +tl:
      or_right(String.eq(M.dep.hash(dep), hash), Laws.recorded(Al.deps(List.append(&2, Al.Came, tl, ys)), hash),
        recorded_right(tl, ys, hash, e))

# ---------------------------------------------------------------------------
# where it is looked for

# LAW: a commit is among some for the planner when it is one of them
law among_same:
  for srcs: List<&2, M.Source>
  for +src: M.Source
  {Al.among(srcs, src) == Laws.has.source(srcs, src) : Bool}

def among_same(srcs, src):
  match srcs:
    case []:
      {==}
    case +hd <> +tl:
      %Equal.sym(Bool, Al.same(hd, src), Laws.one.commit(hd, src), same_same(hd, src))
        : {Bool.or(_, Al.among(tl, src)) == Bool.or(Laws.one.commit(hd, src), Laws.has.source(tl, src)) : Bool}
      Equal.cong(Bool, Bool, b => Bool.or(Laws.one.commit(hd, src), b), Al.among(tl, src), Laws.has.source(tl, src),
        among_same(tl, src))

# LAW: a git source is its own commit
law own_commit:
  for src: M.Source
  for git: {M.source.is_git(src) == True{} : Bool}
  {Laws.one.commit(src, src) == True{} : Bool}

def own_commit(src, git):
  match src:
    case M.Git{+url, +rev, +tag, _root, _nar, _vend}:
      Str.and_true(String.eq(url, url), Bool.and(String.eq(rev, rev), String.eq(tag, tag)), Eq.string_eq_self(url),
        Str.and_true(String.eq(rev, rev), String.eq(tag, tag), Eq.string_eq_self(rev), Eq.string_eq_self(tag)))
    case M.Hub{+named}:
      Eq.bit.absurd(&2, {Laws.one.commit(M.Hub{named}, M.Hub{named}) == True{} : Bool}, git)
    case M.Member{+path, +named}:
      Eq.bit.absurd(&2, {Laws.one.commit(M.Member{path, named}, M.Member{path, named}) == True{} : Bool}, git)

# LAW: hashes that share one meet
law meet_on:
  for ks: List<&2, String>
  for +gs: List<&2, String>
  for +want: String
  for +one: {L.seen.holds(ks, want) == True{} : Bool}
  for +two: {L.seen.holds(gs, want) == True{} : Bool}
  {Al.meet(ks, gs) == True{} : Bool}

# LAW: whether it is the first of them or a later one
law meet_on.step:
  for hit: Bool
  for +hd: String
  for +tl: List<&2, String>
  for +gs: List<&2, String>
  for +want: String
  for e: {String.eq(hd, want) == hit : Bool}
  for ih: {L.seen.holds(tl, want) == True{} : Bool} -> {Al.meet(tl, gs) == True{} : Bool}
  for one: {L.any.step(hit, _u => L.seen.holds(tl, want)) == True{} : Bool}
  for +two: {L.seen.holds(gs, want) == True{} : Bool}
  {Bool.or(L.seen.holds(gs, hd), Al.meet(tl, gs)) == True{} : Bool}

def meet_on.step(hit, hd, tl, gs, want, e, ih, one, two):
  match hit:
    case True{}:
      or_left(L.seen.holds(gs, hd), Al.meet(tl, gs),
        (%Equal.sym(String, hd, want, Str.string_eq_true(hd, want, e)) : {L.seen.holds(gs, _) == True{} : Bool}
        two))
    case False{}:
      or_right(L.seen.holds(gs, hd), Al.meet(tl, gs), ih(one))

def meet_on(ks, gs, want, one, two):
  match ks:
    case []:
      Eq.bit.absurd(&2, {Al.meet([], gs) == True{} : Bool}, one)
    case +hd <> +tl:
      meet_on.step(String.eq(hd, want), hd, tl, gs, want, {==}, ih => meet_on(tl, gs, want, ih, two), one, two)

# LAW: the source looked up by a hash is the first dependency's that has it
law of_hash_first:
  for as: List<&2, M.Dep>
  for +dep: M.Dep
  for +bs: List<&2, M.Dep>
  for +hash: String
  for +first: {Laws.recorded(as, hash) == False{} : Bool}
  for +its: {String.eq(M.dep.hash(dep), hash) == True{} : Bool}
  {Al.of.hash(List.append(&2, M.Dep, as, dep <> bs), hash) == M.source.dep(dep) : M.Source}

# LAW: neither side of an `or` that does not hold does
law or_false_left:
  for left: Bool
  for right: Bool
  for e: {Bool.or(left, right) == False{} : Bool}
  {left == False{} : Bool}

def or_false_left(left, _right, e):
  match left:
    case True{}:
      e
    case False{}:
      {==}

# LAW: nor the right one
law or_false_right:
  for left: Bool
  for right: Bool
  for e: {Bool.or(left, right) == False{} : Bool}
  {right == False{} : Bool}

def or_false_right(left, right, e):
  match left:
    case True{}:
      Eq.bit.absurd2(&2, {right == False{} : Bool}, e)
    case False{}:
      e

def of_hash_first(as, dep, bs, hash, first, its):
  match as:
    case []:
      match dep:
        case M.Dep{_name, +dh, _entry, +src}:
          Equal.cong(Bool, M.Source, b => Al.of.hash.at(b, src, _u => Al.of.hash(bs, hash)), String.eq(dh, hash),
            True{}, its)
    case M.Dep{+name, +dh, +entry, +src} <> +tl:
      +rest = Al.of.hash(List.append(&2, M.Dep, tl, dep <> bs), hash)
      %Equal.sym(Bool, String.eq(dh, hash), False{}, or_false_left(String.eq(dh, hash), Laws.recorded(tl, hash), first))
        : {Al.of.hash.at(_, src, _u => rest) == M.source.dep(dep) : M.Source}
      of_hash_first(tl, dep, bs, hash, or_false_right(String.eq(dh, hash), Laws.recorded(tl, hash), first), its)

# LAW: a commit that is looked in is, whatever is put in front of it
law put_keeps:
  for hit: Bool
  for +one: M.Source
  for +rest: List<&2, M.Source>
  for +src: M.Source
  for e: {Laws.has.source(rest, src) == True{} : Bool}
  {Laws.has.source(Al.lookup.put(hit, one, rest), src) == True{} : Bool}

def put_keeps(hit, one, rest, src, e):
  match hit:
    case True{}:
      or_right(Laws.one.commit(one, src), Laws.has.source(rest, src), e)
    case False{}:
      e

# LAW: a git commit put in front, unless it is there, is there
law put_there:
  for there: Bool
  for +src: M.Source
  for +rest: List<&2, M.Source>
  for e: {Al.among(rest, src) == there : Bool}
  for git: {M.source.is_git(src) == True{} : Bool}
  {Laws.has.source(Al.lookup.put(Bool.not(there), src, rest), src) == True{} : Bool}

def put_there(there, src, rest, e, git):
  match there:
    case True{}:
      %among_same(rest, src) : {_ == True{} : Bool}
      e
    case False{}:
      or_left(Laws.one.commit(src, src), Laws.has.source(rest, src), own_commit(src, git))

def Laws.importers_commit_searched(
  xs,
  hash,
  src,
  hub,
  how,
  manifest,
  ss,
  ys,
  as,
  dep,
  bs,
  gs,
  first,
  its,
  git,
  want,
  imports,
  missing
):
  match xs:
    case []:
      +ds = List.append(&2, M.Dep, as, dep <> bs)
      +rest = Al.lookup(ys, ds, gs)
      +from = M.source.dep(dep)
      %Equal.sym(M.Source, Al.of.hash(ds, hash), from, of_hash_first(as, dep, bs, hash, first, its))
        : {Laws.has.source(Al.lookup.put(Bool.and(Al.meet(L.kids(ss), gs), Bool.and(M.source.is_git(_),
          Bool.not(Al.among(rest, _)))), _, rest), from) == True{} : Bool}
      %Equal.sym(Bool, Al.meet(L.kids(ss), gs), True{}, meet_on(L.kids(ss), gs, want, imports, missing))
        : {Laws.has.source(Al.lookup.put(Bool.and(_, Bool.and(M.source.is_git(from), Bool.not(Al.among(rest, from)))),
          from, rest), from) == True{} : Bool}
      %Equal.sym(Bool, M.source.is_git(from), True{}, git)
        : {Laws.has.source(Al.lookup.put(Bool.and(_, Bool.not(Al.among(rest, from))), from, rest), from) == True{}
          : Bool}
      put_there(Al.among(rest, from), from, rest, {==}, git)
    case W.Reply{+ask, +answer} <> +tl:
      +ds = List.append(&2, M.Dep, as, dep <> bs)
      +rest = Al.lookup(List.append(&2, W.Reply, tl, W.Reply{W.Pkg{hash, src, hub}, W.Got{how, manifest, ss}} <> ys),
        ds, gs)
      +one = Al.of.hash(ds, W.ask.hash(ask))
      put_keeps(Bool.and(Al.lacks(answer, gs), Bool.and(M.source.is_git(one), Bool.not(Al.among(rest, one)))), one,
        rest, M.source.dep(dep), Laws.importers_commit_searched(tl, hash, src, hub, how, manifest, ss, ys, as, dep, bs,
          gs, first, its, git, want, imports, missing))

# LAW: where a package lies in a commit says nothing about which commit it is
law seen_alike:
  for seen: List<&2, M.Source>
  for +url: String
  for +rev: String
  for +tag: String
  for +root: String
  for +nar: String
  for +vend: Bool
  for +oroot: String
  for +onar: String
  for +ovend: Bool
  {Laws.has.source(seen, M.Git{url, rev, tag, root, nar, vend})
    == Laws.has.source(seen, M.Git{url, rev, tag, oroot, onar, ovend}) : Bool}

def seen_alike(seen, url, rev, tag, root, nar, vend, oroot, onar, ovend):
  match seen:
    case []:
      {==}
    case hd <> +tl:
      match hd:
        case M.Git{+hurl, +hrev, +htag, _hroot, _hnar, _hvend}:
          Equal.cong(Bool, Bool, b => Bool.or(Bool.and(String.eq(hurl, url), Bool.and(String.eq(hrev, rev),
            String.eq(htag, tag))), b), Laws.has.source(tl, M.Git{url, rev, tag, root, nar, vend}),
            Laws.has.source(tl, M.Git{url, rev, tag, oroot, onar, ovend}),
            seen_alike(tl, url, rev, tag, root, nar, vend, oroot, onar, ovend))
        case M.Hub{_named}:
          seen_alike(tl, url, rev, tag, root, nar, vend, oroot, onar, ovend)
        case M.Member{_path, _named}:
          seen_alike(tl, url, rev, tag, root, nar, vend, oroot, onar, ovend)

# LAW: a source that is the commit of another is one that was not looked in,
# when the other was not
law same_commit:
  for one: M.Source
  for two: M.Source
  for +seen: List<&2, M.Source>
  for +e: {Laws.one.commit(one, two) == True{} : Bool}
  {Laws.has.source(seen, one) == Laws.has.source(seen, two) : Bool}

def same_commit(one, two, seen, e):
  match one two:
    case M.Git{+url, +rev, +tag, +root, +nar, +vend} M.Git{+ourl, +orev, +otag, +oroot, +onar, +ovend}:
      +more = Eq.and.right(String.eq(url, ourl), Bool.and(String.eq(rev, orev), String.eq(tag, otag)), e)
      +eu = Str.string_eq_true(url, ourl, Eq.and.left(String.eq(url, ourl),
        Bool.and(String.eq(rev, orev), String.eq(tag, otag)), e))
      +er = Str.string_eq_true(rev, orev, Eq.and.left(String.eq(rev, orev), String.eq(tag, otag), more))
      +et = Str.string_eq_true(tag, otag, Eq.and.right(String.eq(rev, orev), String.eq(tag, otag), more))
      %eu : {Laws.has.source(seen, M.Git{url, rev, tag, root, nar, vend})
        == Laws.has.source(seen, M.Git{_, orev, otag, oroot, onar, ovend}) : Bool}
      %er : {Laws.has.source(seen, M.Git{url, rev, tag, root, nar, vend})
        == Laws.has.source(seen, M.Git{url, _, otag, oroot, onar, ovend}) : Bool}
      %et : {Laws.has.source(seen, M.Git{url, rev, tag, root, nar, vend})
        == Laws.has.source(seen, M.Git{url, rev, _, oroot, onar, ovend}) : Bool}
      seen_alike(seen, url, rev, tag, root, nar, vend, oroot, onar, ovend)
    case M.Git{+url, +rev, +tag, +root, +nar, +vend} M.Hub{+named}:
      Eq.bit.absurd(&2, {Laws.has.source(seen, M.Git{url, rev, tag, root, nar, vend})
        == Laws.has.source(seen, M.Hub{named}) : Bool}, e)
    case M.Git{+url, +rev, +tag, +root, +nar, +vend} M.Member{+path, +named}:
      Eq.bit.absurd(&2, {Laws.has.source(seen, M.Git{url, rev, tag, root, nar, vend})
        == Laws.has.source(seen, M.Member{path, named}) : Bool}, e)
    case M.Hub{+named} +other:
      Eq.bit.absurd(&2, {Laws.has.source(seen, M.Hub{named}) == Laws.has.source(seen, other) : Bool}, e)
    case M.Member{+path, +named} +other:
      Eq.bit.absurd(&2, {Laws.has.source(seen, M.Member{path, named}) == Laws.has.source(seen, other) : Bool}, e)

# LAW: a commit is kept to look in when it is new
law fresh_one:
  for here: Bool
  for +hd: M.Source
  for +tl: List<&2, M.Source>
  for +seen: List<&2, M.Source>
  for +src: M.Source
  for +e: {Laws.one.commit(hd, src) == here : Bool}
  for ih: {Laws.has.source(tl, src) == True{} : Bool} -> {Laws.has.source(Al.fresh(tl, seen), src) == True{} : Bool}
  for asked: {Bool.or(here, Laws.has.source(tl, src)) == True{} : Bool}
  for +new: {Laws.has.source(seen, src) == False{} : Bool}
  {Laws.has.source(Al.lookup.put(Bool.not(Al.among(seen, hd)), hd, Al.fresh(tl, seen)), src) == True{} : Bool}

def fresh_one(here, hd, tl, seen, src, e, ih, asked, new):
  match here:
    case True{}:
      +rest = Al.fresh(tl, seen)
      %Equal.sym(Bool, Al.among(seen, hd), Laws.has.source(seen, hd), among_same(seen, hd))
        : {Laws.has.source(Al.lookup.put(Bool.not(_), hd, rest), src) == True{} : Bool}
      %Equal.sym(Bool, Laws.has.source(seen, hd), Laws.has.source(seen, src), same_commit(hd, src, seen, e))
        : {Laws.has.source(Al.lookup.put(Bool.not(_), hd, rest), src) == True{} : Bool}
      %Equal.sym(Bool, Laws.has.source(seen, src), False{}, new)
        : {Laws.has.source(Al.lookup.put(Bool.not(_), hd, rest), src) == True{} : Bool}
      or_left(Laws.one.commit(hd, src), Laws.has.source(rest, src), e)
    case False{}:
      put_keeps(Bool.not(Al.among(seen, hd)), hd, Al.fresh(tl, seen), src, ih(asked))

def Laws.new_commits_searched(srcs, seen, src, asked, new):
  match srcs:
    case []:
      asked
    case +hd <> +tl:
      fresh_one(Laws.one.commit(hd, src), hd, tl, seen, src, {==}, ih => Laws.new_commits_searched(tl, seen, src, ih,
        new), asked, new)

# LAW: a commit is kept only when it is new
law fresh_new:
  for there: Bool
  for +hd: M.Source
  for +rest: List<&2, M.Source>
  for +seen: List<&2, M.Source>
  for +src: M.Source
  for +e: {Al.among(seen, hd) == there : Bool}
  for ih: {Laws.has.source(rest, src) == True{} : Bool} -> {Laws.has.source(seen, src) == False{} : Bool}
  for asked: {Laws.has.source(Al.lookup.put(Bool.not(there), hd, rest), src) == True{} : Bool}
  {Laws.has.source(seen, src) == False{} : Bool}

# LAW: whether it is this one or a later one
law fresh_new.either:
  for one: Bool
  for +hd: M.Source
  for +rest: List<&2, M.Source>
  for +seen: List<&2, M.Source>
  for +src: M.Source
  for +here: {Laws.one.commit(hd, src) == one : Bool}
  for +e: {Al.among(seen, hd) == False{} : Bool}
  for ih: {Laws.has.source(rest, src) == True{} : Bool} -> {Laws.has.source(seen, src) == False{} : Bool}
  for asked: {Bool.or(one, Laws.has.source(rest, src)) == True{} : Bool}
  {Laws.has.source(seen, src) == False{} : Bool}

def fresh_new.either(one, hd, rest, seen, src, here, e, ih, asked):
  match one:
    case True{}:
      %same_commit(hd, src, seen, here) : {_ == False{} : Bool}
      %among_same(seen, hd) : {_ == False{} : Bool}
      e
    case False{}:
      ih(asked)

def fresh_new(there, hd, rest, seen, src, e, ih, asked):
  match there:
    case True{}:
      ih(asked)
    case False{}:
      fresh_new.either(Laws.one.commit(hd, src), hd, rest, seen, src, {==}, e, ih, asked)

def Laws.none_searched_twice(srcs, seen, src, asked):
  match srcs:
    case []:
      Eq.bit.absurd(&2, {Laws.has.source(seen, src) == False{} : Bool}, asked)
    case +hd <> +tl:
      fresh_new(Al.among(seen, hd), hd, Al.fresh(tl, seen), seen, src, {==}, ih => Laws.none_searched_twice(tl, seen,
        src, ih), asked)

# LAW: `or` is associative
law or_assoc:
  for a: Bool
  for b: Bool
  for c: Bool
  {Bool.or(a, Bool.or(b, c)) == Bool.or(Bool.or(a, b), c) : Bool}

def or_assoc(a, _b, _c):
  match a:
    case True{}:
      {==}
    case False{}:
      {==}

# LAW: a commit is in two lists of them when it is in one
law source_append:
  for srcs: List<&2, M.Source>
  for +seen: List<&2, M.Source>
  for +src: M.Source
  {Laws.has.source(List.append(&2, M.Source, srcs, seen), src)
    == Bool.or(Laws.has.source(srcs, src), Laws.has.source(seen, src)) : Bool}

def source_append(srcs, seen, src):
  match srcs:
    case []:
      {==}
    case +hd <> +tl:
      +here = Laws.one.commit(hd, src)
      +both = Laws.has.source(List.append(&2, M.Source, tl, seen), src)
      Equal.trans(Bool, Bool.or(here, both), Bool.or(here, Bool.or(Laws.has.source(tl, src), Laws.has.source(seen,
        src))), Bool.or(Bool.or(here, Laws.has.source(tl, src)), Laws.has.source(seen, src)),
        Equal.cong(Bool, Bool, b => Bool.or(here, b), both, Bool.or(Laws.has.source(tl, src), Laws.has.source(seen,
          src)), source_append(tl, seen, src)),
        or_assoc(here, Laws.has.source(tl, src), Laws.has.source(seen, src)))

def Laws.searched_is_looked_in(_pool, seen, srcs, _us, src):
  source_append(srcs, seen, src)

def Laws.searched_is_asked(xs, url, rev, tag, root, nar, vend, ys):
  match xs:
    case []:
      {==}
    case +hd <> +tl:
      +one : Up.Ask = Up.Clone{M.source.url(hd), M.source.rev(hd)}
      Equal.cong(List<&2, Up.Ask>, List<&2, Up.Ask>, l => one <> l,
        Al.asks(List.append(&2, M.Source, tl, M.Git{url, rev, tag, root, nar, vend} <> ys)),
        List.append(&2, Up.Ask, Al.asks(tl), Up.Clone{url, rev} <> Al.asks(ys)),
        Laws.searched_is_asked(tl, url, rev, tag, root, nar, vend, ys))

# LAW: the packages of an answered checkout are among those heard
law checkout_heard:
  for xs: List<&2, M.Source>
  for +src: M.Source
  for +ys: List<&2, M.Source>
  for +us: List<&2, Up.Reply>
  for +nar: String
  for +fs: List<&2, K.Source>
  for +hash: String
  for +said: {Up.heard(us, Up.Clone{M.source.url(src), M.source.rev(src)}) == Up.Heard{Up.Cloned{nar, fs}} : Up.Heard}
  for +there: {Laws.recorded(Al.deps(Al.came(src, nar, fs)), hash) == True{} : Bool}
  {Laws.recorded(Al.deps(Al.heard(List.append(&2, M.Source, xs, src <> ys), us)), hash) == True{} : Bool}

def checkout_heard(xs, src, ys, us, nar, fs, hash, said, there):
  match xs:
    case []:
      +rest = Al.heard(ys, us)
      %Equal.sym(Up.Heard, Up.heard(us, Up.Clone{M.source.url(src), M.source.rev(src)}), Up.Heard{Up.Cloned{nar, fs}},
        said)
        : {Laws.recorded(Al.deps(List.append(&2, Al.Came, Al.came(src, AP.co.nar(AP.co.heard(_)),
          AP.co.files(AP.co.heard(_))), rest)), hash) == True{} : Bool}
      recorded_left(Al.came(src, nar, fs), rest, hash, there)
    case +hd <> +tl:
      +co = AP.co.heard(Up.heard(us, Up.Clone{M.source.url(hd), M.source.rev(hd)}))
      recorded_right(Al.came(hd, AP.co.nar(co), AP.co.files(co)),
        Al.heard(List.append(&2, M.Source, tl, src <> ys), us), hash,
        checkout_heard(tl, src, ys, us, nar, fs, hash, said, there))

def Laws.searched_is_known(pool, _seen, xs, src, ys, us, nar, fs, hash, said, there):
  recorded_left(Al.heard(List.append(&2, M.Source, xs, src <> ys), us), pool, hash,
    checkout_heard(xs, src, ys, us, nar, fs, hash, said, there))

def Laws.known_stays(pool, _seen, srcs, us, hash, there):
  recorded_right(Al.heard(srcs, us), pool, hash, there)

# LAW: a git source looked up by a hash is the commit of a dependency
law of_hash_commit:
  for ds: List<&2, M.Dep>
  for +hash: String
  for +git: {M.source.is_git(Al.of.hash(ds, hash)) == True{} : Bool}
  {Laws.has.commit(ds, Al.of.hash(ds, hash)) == True{} : Bool}

# LAW: whether it is the first of them or a later one
law of_hash_commit.step:
  for hit: Bool
  for +src: M.Source
  for +tl: List<&2, M.Dep>
  for +hash: String
  for ih: {M.source.is_git(Al.of.hash(tl, hash)) == True{} : Bool}
    -> {Laws.has.commit(tl, Al.of.hash(tl, hash)) == True{} : Bool}
  for git: {M.source.is_git(Al.of.hash.at(hit, src, _u => Al.of.hash(tl, hash))) == True{} : Bool}
  {Bool.or(Laws.one.commit(src, Al.of.hash.at(hit, src, _u => Al.of.hash(tl, hash))),
    Laws.has.commit(tl, Al.of.hash.at(hit, src, _u => Al.of.hash(tl, hash)))) == True{} : Bool}

def of_hash_commit.step(hit, src, tl, hash, ih, git):
  match hit:
    case True{}:
      or_left(Laws.one.commit(src, src), Laws.has.commit(tl, src), own_commit(src, git))
    case False{}:
      +from = Al.of.hash(tl, hash)
      or_right(Laws.one.commit(src, from), Laws.has.commit(tl, from), ih(git))

def of_hash_commit(ds, hash, git):
  match ds:
    case []:
      Eq.bit.absurd(&2, {Laws.has.commit([], M.Hub{""}) == True{} : Bool}, git)
    case M.Dep{_name, +dh, _entry, +src} <> +tl:
      of_hash_commit.step(String.eq(dh, hash), src, tl, hash, ih => of_hash_commit(tl, hash, ih), git)

# LAW: a commit put in front is a dependency's when it is git's and looked up
law put_sourced:
  for hit: Bool
  for +left: Bool
  for +right: Bool
  for +src: M.Source
  for +rest: List<&2, M.Source>
  for +ds: List<&2, M.Dep>
  for +hash: String
  for +same: {Al.of.hash(ds, hash) == src : M.Source}
  for e: {Bool.and(left, Bool.and(M.source.is_git(src), right)) == hit : Bool}
  for +ih: {Laws.all.sources(rest, ds) == True{} : Bool}
  {Laws.all.sources(Al.lookup.put(hit, src, rest), ds) == True{} : Bool}

def put_sourced(hit, left, right, src, rest, ds, hash, same, e, ih):
  match hit:
    case True{}:
      Str.and_true(Laws.has.commit(ds, src), Laws.all.sources(rest, ds),
        (%same : {Laws.has.commit(ds, _) == True{} : Bool}
        of_hash_commit(ds, hash,
          (%Equal.sym(M.Source, Al.of.hash(ds, hash), src, same) : {M.source.is_git(_) == True{} : Bool}
          Eq.and.left(M.source.is_git(src), right, Eq.and.right(left, Bool.and(M.source.is_git(src), right), e))))), ih)
    case False{}:
      ih

def Laws.only_dependencies_searched(rs, ds, gs):
  match rs:
    case []:
      {==}
    case W.Reply{+ask, +answer} <> +tl:
      +rest = Al.lookup(tl, ds, gs)
      +src = Al.of.hash(ds, W.ask.hash(ask))
      put_sourced(Bool.and(Al.lacks(answer, gs), Bool.and(M.source.is_git(src), Bool.not(Al.among(rest, src)))),
        Al.lacks(answer, gs), Bool.not(Al.among(rest, src)), src, rest, ds, W.ask.hash(ask), {==}, {==},
        Laws.only_dependencies_searched(tl, ds, gs))

# ---------------------------------------------------------------------------
# the packages of a commit

# LAW: two lists of packages are packages of a commit when each is
law packages_append:
  for xs: List<&2, Al.Came>
  for +ys: List<&2, Al.Came>
  for +src: M.Source
  for +fs: List<&2, K.Source>
  for +left: {Laws.all.packages(Al.deps(xs), src, fs) == True{} : Bool}
  for +right: {Laws.all.packages(Al.deps(ys), src, fs) == True{} : Bool}
  {Laws.all.packages(Al.deps(List.append(&2, Al.Came, xs, ys)), src, fs) == True{} : Bool}

def packages_append(xs, ys, src, fs, left, right):
  match xs:
    case []:
      right
    case Al.Came{+dep, _laid} <> +tl:
      Str.and_true(Laws.is.package(dep, src, fs), Laws.all.packages(Al.deps(List.append(&2, Al.Came, tl, ys)), src, fs),
        Eq.and.left(Laws.is.package(dep, src, fs), Laws.all.packages(Al.deps(tl), src, fs), left),
        packages_append(tl, ys, src, fs,
          Eq.and.right(Laws.is.package(dep, src, fs), Laws.all.packages(Al.deps(tl), src, fs), left), right))

# LAW: a package that was walked, by a hash it goes by, is the one its commit
# holds
law one_package:
  for +name: String
  for +url: String
  for +rev: String
  for +tag: String
  for +root: String
  for +nar: String
  for +vend: Bool
  for +fs: List<&2, K.Source>
  for +entry: String
  for +hash: String
  for +at: String
  for +files: List<&2, K.Source>
  for +sums: List<&2, K.Item>
  for walked: {K.of(entry, fs) == K.Walked{hash, at, files, sums} : K.Walked}
  for +goes: {Laws.goes.by(hash, sums, name) == True{} : Bool}
  {Laws.is.package(M.Dep{name, name, entry, M.Git{url, rev, tag, at, nar, False{}}},
    M.Git{url, rev, tag, root, nar, vend}, fs) == True{} : Bool}

def one_package(name, url, rev, tag, root, nar, vend, fs, entry, hash, at, files, sums, walked, goes):
  +dep : M.Dep = M.Dep{name, name, entry, M.Git{url, rev, tag, at, nar, False{}}}
  +src : M.Source = M.Git{url, rev, tag, root, nar, vend}
  %Equal.sym(K.Walked, K.of(entry, fs), K.Walked{hash, at, files, sums}, walked)
    : {Bool.and(Laws.is.walked(_, name, at), Bool.and(Laws.by.hash(dep), Laws.one.commit(src, M.source.dep(dep))))
      == True{} : Bool}
  Str.and_true(Bool.and(String.eq(at, at), Laws.goes.by(hash, sums, name)),
    Bool.and(String.eq(name, name), Laws.one.commit(src, M.source.dep(dep))),
    Str.and_true(String.eq(at, at), Laws.goes.by(hash, sums, name), Eq.string_eq_self(at), goes),
    Str.and_true(String.eq(name, name), Laws.one.commit(src, M.source.dep(dep)), Eq.string_eq_self(name),
      Str.and_true(String.eq(url, url), Bool.and(String.eq(rev, rev), String.eq(tag, tag)), Eq.string_eq_self(url),
        Str.and_true(String.eq(rev, rev), String.eq(tag, tag), Eq.string_eq_self(rev), Eq.string_eq_self(tag)))))

# LAW: so is every one a walk gives
law walked_packages:
  for walk: K.Walked
  for +url: String
  for +rev: String
  for +tag: String
  for +root: String
  for +nar: String
  for +vend: Bool
  for +got: String
  for +fs: List<&2, K.Source>
  for +entry: String
  for +e: {K.of(entry, fs) == walk : K.Walked}
  {Laws.all.packages(Al.deps(Al.came.walked(walk, M.Git{url, rev, tag, root, nar, vend}, entry, got)),
    M.Git{url, rev, tag, root, nar, vend}, fs) == True{} : Bool}

def walked_packages(walk, url, rev, tag, root, nar, vend, _got, fs, entry, e):
  match walk:
    case K.Walked{+hash, +at, +files, +sums}:
      +src : M.Source = M.Git{url, rev, tag, root, nar, vend}
      +from : M.Source = M.Git{url, rev, tag, at, nar, False{}}
      +h2 = K.hash_of(K.readmeless(sums))
      +h3 = K.hash_of(K.bare(K.readmeless(sums)))
      +g1 = or_left(String.eq(hash, hash), Bool.or(String.eq(h2, hash), String.eq(h3, hash)), Eq.string_eq_self(hash))
      +g2 = or_right(String.eq(hash, h2), Bool.or(String.eq(h2, h2), String.eq(h3, h2)),
        or_left(String.eq(h2, h2), String.eq(h3, h2), Eq.string_eq_self(h2)))
      +g3 = or_right(String.eq(hash, h3), Bool.or(String.eq(h2, h3), String.eq(h3, h3)),
        or_right(String.eq(h2, h3), String.eq(h3, h3), Eq.string_eq_self(h3)))
      Str.and_true(Laws.is.package(M.Dep{hash, hash, entry, from}, src, fs),
        Bool.and(Laws.is.package(M.Dep{h2, h2, entry, from}, src, fs),
          Bool.and(Laws.is.package(M.Dep{h3, h3, entry, from}, src, fs), True{})),
        one_package(hash, url, rev, tag, root, nar, vend, fs, entry, hash, at, files, sums, e, g1),
        Str.and_true(Laws.is.package(M.Dep{h2, h2, entry, from}, src, fs),
          Bool.and(Laws.is.package(M.Dep{h3, h3, entry, from}, src, fs), True{}),
          one_package(h2, url, rev, tag, root, nar, vend, fs, entry, hash, at, files, sums, e, g2),
          Str.and_true(Laws.is.package(M.Dep{h3, h3, entry, from}, src, fs), True{},
            one_package(h3, url, rev, tag, root, nar, vend, fs, entry, hash, at, files, sums, e, g3), {==})))
    case K.Asks{_at}:
      {==}
    case K.Refused{_why}:
      {==}

# LAW: and every one of some directories
law dirs_packages:
  for dirs: List<&2, List<&2, String>>
  for +url: String
  for +rev: String
  for +tag: String
  for +root: String
  for +nar: String
  for +vend: Bool
  for +got: String
  for +fs: List<&2, K.Source>
  {Laws.all.packages(Al.deps(Al.came.dirs(dirs, M.Git{url, rev, tag, root, nar, vend}, got, fs)),
    M.Git{url, rev, tag, root, nar, vend}, fs) == True{} : Bool}

def dirs_packages(dirs, url, rev, tag, root, nar, vend, got, fs):
  match dirs:
    case []:
      {==}
    case +hd <> +tl:
      +src : M.Source = M.Git{url, rev, tag, root, nar, vend}
      +entry = Al.entry(fs, hd)
      packages_append(Al.came.walked(K.of(entry, fs), src, entry, got), Al.came.dirs(tl, src, got, fs), src, fs,
        walked_packages(K.of(entry, fs), url, rev, tag, root, nar, vend, got, fs, entry, {==}),
        dirs_packages(tl, url, rev, tag, root, nar, vend, got, fs))

def Laws.package_is_walked(url, rev, tag, root, nar, vend, got, fs):
  dirs_packages([] <> Ws.dirs.of(Pk.nested(fs)), url, rev, tag, root, nar, vend, got, fs)

# LAW: the package a directory's walk made is one of the packages found
law dir_found:
  for +dir: List<&2, String>
  for +tl: List<&2, List<&2, String>>
  for +src: M.Source
  for +got: String
  for +fs: List<&2, K.Source>
  for +hash: String
  for +root: String
  for +files: List<&2, K.Source>
  for +sums: List<&2, K.Item>
  for walked: {K.of(Al.entry(fs, dir), fs) == K.Walked{hash, root, files, sums} : K.Walked}
  {Laws.recorded(Al.deps(Al.came.dirs(dir <> tl, src, got, fs)), hash) == True{} : Bool}

def dir_found(dir, tl, src, got, fs, hash, root, files, sums, walked):
  +entry = Al.entry(fs, dir)
  +rest = Al.came.dirs(tl, src, got, fs)
  +made : K.Walked = K.Walked{hash, root, files, sums}
  %Equal.sym(K.Walked, K.of(entry, fs), made, walked)
    : {Laws.recorded(Al.deps(List.append(&2, Al.Came, Al.came.walked(_, src, entry, got), rest)), hash) == True{}
      : Bool}
  +from = Al.rooted(src, root)
  +more = Al.came.named([K.hash_of(K.readmeless(sums)), K.hash_of(K.bare(K.readmeless(sums)))], from, entry, got,
    K.manifest_of(sums), K.texts(sums, files))
  recorded_left(Al.came.walked(made, src, entry, got), rest, hash,
    or_left(String.eq(hash, hash), Laws.recorded(Al.deps(more), hash), Eq.string_eq_self(hash)))

def Laws.top_package_found(src, got, fs, hash, root, files, sums, walked):
  dir_found([], Ws.dirs.of(Pk.nested(fs)), src, got, fs, hash, root, files, sums, walked)

# LAW: wherever its directory stands
law nested_found:
  for as: List<&2, Ws.Ledger>
  for +own: Ws.Ledger
  for +bs: List<&2, Ws.Ledger>
  for +src: M.Source
  for +got: String
  for +fs: List<&2, K.Source>
  for +hash: String
  for +root: String
  for +files: List<&2, K.Source>
  for +sums: List<&2, K.Item>
  for +walked: {K.of(Al.entry(fs, Ws.ledger.dir(own)), fs) == K.Walked{hash, root, files, sums} : K.Walked}
  {Laws.recorded(Al.deps(Al.came.dirs(Ws.dirs.of(List.append(&2, Ws.Ledger, as, own <> bs)), src, got, fs)), hash)
    == True{} : Bool}

def nested_found(as, own, bs, src, got, fs, hash, root, files, sums, walked):
  match as:
    case []:
      dir_found(Ws.ledger.dir(own), Ws.dirs.of(bs), src, got, fs, hash, root, files, sums, walked)
    case +hd <> +tl:
      +entry = Al.entry(fs, Ws.ledger.dir(hd))
      recorded_right(Al.came.walked(K.of(entry, fs), src, entry, got),
        Al.came.dirs(Ws.dirs.of(List.append(&2, Ws.Ledger, tl, own <> bs)), src, got, fs), hash,
        nested_found(tl, own, bs, src, got, fs, hash, root, files, sums, walked))

def Laws.nested_package_found(src, got, fs, as, own, bs, nested, hash, root, files, sums, walked):
  +top = Al.entry(fs, [])
  %nested : {Laws.recorded(Al.deps(Al.came.dirs([] <> Ws.dirs.of(_), src, got, fs)), hash) == True{} : Bool}
  recorded_right(Al.came.walked(K.of(top, fs), src, top, got),
    Al.came.dirs(Ws.dirs.of(List.append(&2, Ws.Ledger, as, own <> bs)), src, got, fs), hash,
    nested_found(as, own, bs, src, got, fs, hash, root, files, sums, walked))

# ---------------------------------------------------------------------------
# the lock that is made

def Laws.ledger_then_along(_name, _entry, _bin, _hub, _pubas, _pubver, _ds, _ts, _cs):
  {==}

# LAW: the ledger written with what comes along reads as itself
law book_reads:
  for +mm: M.Manifest
  for +fit: {Rend.renderable(mm) == True{} : Bool}
  for +once: {D3.once(M.Good{mm}) == True{} : Bool}
  for back: RB.ReadsBack(Asks.ledger([], mm))
  {Book.read(Al.book(mm)) == M.Good{mm} : M.Read}

def book_reads(mm, fit, once, back):
  Back.asks_read_back([], mm, fit, once, back)

def Laws.goes_on_plain(cs, mm, _nx, world, fit, once, back):
  match world:
    case W.World{_args, _ledger, _listing, _replies, _ups}:
      book_reads(Al.joined(mm, cs), fit, once, back)

def Laws.goes_on_no_upgrade(_cs, _mm, _nx, world):
  match world:
    case W.World{_args, _ledger, _listing, _replies, _ups}:
      {==}

# LAW: a ledger with nothing missing ends its lock
law read_ends:
  for led: M.Read
  for +nx: Up.Next
  for +world: W.World
  for +known: Al.Known
  for none: {Al.gone(W.replies.of(nx, Al.replies(world))) == [] : List<&2, String>}
  {Al.next.read(led, nx, world, known) == Al.Ends{} : Al.Next}

def read_ends(led, nx, world, known, none):
  match led:
    case M.Bad{_why}:
      {==}
    case M.Good{+mm}:
      %Equal.sym(List<&2, String>, Al.gone(W.replies.of(nx, Al.replies(world))), [], none)
        : {Al.next.gone(_, mm, nx, world, known) == Al.Ends{} : Al.Next}
      {==}

def Laws.nothing_missing_ends(args, ledger, listing, rs, ups, known, none):
  +nx = W.next(args, ledger, ups)
  read_ends(Up.next.model(nx), nx, W.World{args, ledger, listing, rs, ups}, known, none)

def Laws.found_goes_on(_hd, _tl, _mm, _nx, _world, _srcs):
  {==}

def Laws.none_found_searches(_mm, _nx, _world, _src, _tl):
  {==}

def Laws.nowhere_left_ends(_mm, _nx, _world):
  {==}

def Laws.onward_moves(_world, _known):
  {==}

def Laws.end_stays(_known):
  {==}

def Laws.begins_with_held(_ds):
  {==}

def Laws.made_ends(_world, _known):
  {==}

def Laws.lock_as_it_was(_held, _back, _world, _pl):
  {==}

# ---------------------------------------------------------------------------
# the lock that is rewritten

# LAW: a git source is one whose commit another can be
law commit_is_git:
  for ds: List<&2, M.Dep>
  for +src: M.Source
  for e: {Laws.has.commit(ds, src) == True{} : Bool}
  {M.source.is_git(src) == True{} : Bool}

# LAW: as is every source one of them is the commit of
law one_is_git:
  for one: M.Source
  for src: M.Source
  for goal: Bool
  for ih: {goal == True{} : Bool} -> {M.source.is_git(src) == True{} : Bool}
  for e: {Bool.or(Laws.one.commit(one, src), goal) == True{} : Bool}
  {M.source.is_git(src) == True{} : Bool}

def one_is_git(one, src, _goal, ih, e):
  match one:
    case M.Git{_url, _rev, _tag, _root, _nar, _vend}:
      match src:
        case M.Git{_ourl, _orev, _otag, _oroot, _onar, _ovend}:
          {==}
        case M.Hub{_named}:
          ih(e)
        case M.Member{_path, _named}:
          ih(e)
    case M.Hub{_named}:
      ih(e)
    case M.Member{_path, _named}:
      ih(e)

def commit_is_git(ds, src, e):
  match ds:
    case []:
      Eq.bit.absurd(&2, {M.source.is_git(src) == True{} : Bool}, e)
    case +hd <> +tl:
      one_is_git(M.source.dep(hd), src, Laws.has.commit(tl, src), ih => commit_is_git(tl, src, ih), e)

# LAW: a package that fits is taken, whatever a lock recorded before it
law held_reached:
  for hit: Bool
  for +one: M.Dep
  for +rest: List<&2, Al.Came>
  for +ds: List<&2, M.Dep>
  for +hash: String
  for ih: {Laws.recorded(Al.deps(Al.taken(rest, ds)), hash) == True{} : Bool}
  {Laws.recorded(Al.deps(Al.taken(Al.held.put(hit, one, rest), ds)), hash) == True{} : Bool}

def held_reached(hit, one, rest, ds, hash, ih):
  match hit:
    case True{}:
      +left = Al.taken(rest, ds)
      taken_keeps(takes(left, one, ds), Al.Came{one, []}, left, hash, ih)
    case False{}:
      ih

# LAW: a dependency goes by its hash when its name is the hash
law own_name:
  for dep: M.Dep
  {Laws.by.hash(dep) == String.eq(M.dep.name(dep), M.dep.hash(dep)) : Bool}

def own_name(dep):
  match dep:
    case M.Dep{_name, _hash, _entry, _src}:
      {==}

def Laws.taken_again(xs, dep, ys, ds, named, new, commit):
  match xs:
    case []:
      +left = Al.taken(Al.held(ys), ds)
      +is_own : {String.eq(M.dep.name(dep), M.dep.hash(dep)) == True{} : Bool} =
        (%own_name(dep) : {_ == True{} : Bool}
        named)
      %Equal.sym(Bool, String.eq(M.dep.name(dep), M.dep.hash(dep)), True{}, is_own)
        : {Laws.recorded(Al.deps(Al.taken(Al.held.put(Bool.and(_, M.source.is_git(M.source.dep(dep))), dep,
          Al.held(ys)), ds)), M.dep.hash(dep)) == True{} : Bool}
      %Equal.sym(Bool, M.source.is_git(M.source.dep(dep)), True{}, commit_is_git(ds, M.source.dep(dep), commit))
        : {Laws.recorded(Al.deps(Al.taken(Al.held.put(_, dep, Al.held(ys)), ds)), M.dep.hash(dep)) == True{} : Bool}
      fitting_taken(Al.holds(Al.deps(left), M.dep.hash(dep)), dep, [], left, ds, {==},
        fits_when(dep, ds, new, commit))
    case +hd <> +tl:
      held_reached(Bool.and(String.eq(M.dep.name(hd), M.dep.hash(hd)), M.source.is_git(M.source.dep(hd))), hd,
        Al.held(List.append(&2, M.Dep, tl, dep <> ys)), ds, M.dep.hash(dep),
        Laws.taken_again(tl, dep, ys, ds, named, new, commit))

def Laws.begins_with_those(was, mm, pool, hd, tl, read, some, fit, once, back):
  %Equal.sym(M.Read, Book.read(was), M.Good{mm}, read)
    : {Book.read(Al.ledger.read(_, pool, was)) == M.Good{Al.joined(mm, hd <> tl)} : M.Read}
  %Equal.sym(List<&2, Al.Came>, Al.taken(pool, Al.deps.of(mm)), hd <> tl, some)
    : {Book.read(Al.ledger.put(_, mm, was)) == M.Good{Al.joined(mm, hd <> tl)} : M.Read}
  book_reads(Al.joined(mm, hd <> tl), fit, once, back)

def Laws.begins_as_it_is(was, mm, pool, read, none):
  %Equal.sym(M.Read, Book.read(was), M.Good{mm}, read)
    : {Some{Al.ledger.read(_, pool, was)} == Some{was} : Maybe<&2, Book.Book>}
  %Equal.sym(List<&2, Al.Came>, Al.taken(pool, Al.deps.of(mm)), [], none)
    : {Some{Al.ledger.put(_, mm, was)} == Some{was} : Maybe<&2, Book.Book>}
  {==}

def Laws.unread_as_it_is(was, why, pool, read):
  %Equal.sym(M.Read, Book.read(was), M.Bad{why}, read)
    : {Some{Al.ledger.read(_, pool, was)} == Some{was} : Maybe<&2, Book.Book>}
  {==}

def Laws.upgrade_begins_as_it_is(world, pool, up):
  match world:
    case W.World{+args, +led, +listing, +replies, +ups}:
      +w : W.World = W.World{args, led, listing, replies, ups}
      %Equal.sym(Bool, W.args.upgrade(w), True{}, up)
        : {W.World{args, Al.begin.led(_, led, pool), listing, replies, ups} == w : W.World}
      {==}

def Laws.doctor_reads_the_same(_ledger, _lock, _listing, _rs, _ps):
  {==}

# ---------------------------------------------------------------------------
# what else is written

def Laws.add_edits_kept(_edit, _moves, _hash, _back, _was, _world):
  {==}

def Laws.round_goes_on(_edit, _moves, _hash, _back, _was, _now):
  {==}

def Laws.round_begins(_edit, _moves, _hash, _back, _was, _pool):
  {==}

def Laws.upgrade_ends_as_one(_was, _back, _world, _now, _pl):
  {==}

def Laws.upgrade_stays_one(_was, _back, _world):
  {==}

def Laws.remove_edits_kept(_edit, _back, _was, _world):
  {==}

# LAW: a remove stopped before its lock, by its own plan, `bad`, or by the
# files it reports, `still`, has one plan whatever that lock would be
law stopped_same:
  for bad: Bool
  for still: List<&2, String>
  for +edit: P.Plan
  for +old: P.Plan
  for +new: P.Plan
  for +e: {R.refuses(edit) == bad : Bool}
  for s: {Bool.or(bad, Bool.not(List.is_empty(&2, String, still))) == True{} : Bool}
  {Rel.remove.unless(still, R.join(edit, old, [], RR.tail()))
    == Rel.remove.unless(still, R.join(edit, new, [], RR.tail())) : P.Plan}

def stopped_same(bad, still, edit, old, new, e, s):
  match bad:
    case True{}:
      match still:
        case _hd <> _tl:
          {==}
        case []:
          %Equal.sym(Bool, R.refuses(edit), True{}, e)
            : {R.join.edit(_, edit, old, [], RR.tail()) == R.join.edit(_, edit, new, [], RR.tail()) : P.Plan}
          {==}
    case False{}:
      match still:
        case _hd <> _tl:
          {==}
        case []:
          Eq.bit.absurd(&2, {Rel.remove.unless([], R.join(edit, old, [], RR.tail()))
            == Rel.remove.unless([], R.join(edit, new, [], RR.tail())) : P.Plan}, s)

# LAW: a remove stopped before its lock ends on that refusal, whatever its lock
# would be
law refused_left:
  for ws: Rel.Ws
  for +rw: RP.World
  for +here: String
  for +listing: W.Listing
  for +locks: List<&2, W.Reply>
  for +more: List<&2, W.Reply>
  for r: {Rel.remove.stops(ws, rw) == True{} : Bool}
  {Rel.remove.planned(ws, RR.World{rw, here, listing, locks})
    == Rel.remove.planned(ws, RR.World{rw, here, listing, more}) : P.Plan}

def refused_left(ws, rw, here, listing, locks, more, r):
  match ws:
    case Rel.Own{}:
      +old : RR.World = RR.World{rw, here, listing, locks}
      +new : RR.World = RR.World{rw, here, listing, more}
      %Equal.sym(Bool, R.refuses(RP.plan(rw)), True{}, r)
        : {R.join.edit(_, RP.plan(rw), RR.lock(old), [], RR.tail()) == R.join.edit(_, RP.plan(rw), RR.lock(new), [],
          RR.tail()) : P.Plan}
      {==}
    case Rel.Inside{+root}:
      +edit = Rel.remove.edit(root, rw)
      +old = Rel.at.plan(Rel.rooted.at(root), Rel.lock.plan(Rel.remove.lock(root, RR.World{rw, here, listing, locks})))
      +new = Rel.at.plan(Rel.rooted.at(root), Rel.lock.plan(Rel.remove.lock(root, RR.World{rw, here, listing, more})))
      stopped_same(R.refuses(RP.plan(rw)), Rel.remove.still(root, rw), edit, old, new,
        Rounds.edit_refuses(root, RP.plan(rw)), r)

# LAW: a refused remove takes its step, wherever it runs
law refused_step:
  for ws: Rel.Ws
  for +world: RR.World
  for r: {Rel.remove.stops(ws, RR.remove(world)) == True{} : Bool}
  {RR.Planned{Rel.remove.planned(ws, world)} == Rel.remove.next(ws, world) : RR.Next}

def refused_step(ws, world, r):
  match ws:
    case Rel.Own{}:
      %Equal.sym(Bool, R.refuses(RP.plan(RR.remove(world))), True{}, r)
        : {RR.Planned{RR.plan(world)} == RR.next.made(_, world) : RR.Next}
      {==}
    case Rel.Inside{+root}:
      %Equal.sym(Bool, Rel.remove.stops(Rel.Inside{root}, RR.remove(world)), True{}, r)
        : {RR.Planned{Rel.remove.plan(root, world)} == Rel.remove.next.made(_, root, world) : RR.Next}
      {==}

# LAW: a remove nothing stops has no file to report
law none_stops:
  for edit: Bool
  for still: List<&2, String>
  for s: {Bool.or(edit, Bool.not(List.is_empty(&2, String, still))) == False{} : Bool}
  {still == [] : List<&2, String>}

def none_stops(edit, still, s):
  match edit:
    case True{}:
      Eq.bit.absurd2(&2, {still == [] : List<&2, String>}, s)
    case False{}:
      match still:
        case []:
          {==}
        case hd <> tl:
          Eq.bit.absurd2(&2, {hd <> tl == [] : List<&2, String>}, s)

# LAW: and one that is not refused does, with every answer its lock was given
law going_step:
  for ws: Rel.Ws
  for +rw: RP.World
  for +here: String
  for +listing: W.Listing
  for +locks: List<&2, W.Reply>
  for +rs: List<&2, W.Reply>
  for +r: {Rel.remove.stops(ws, rw) == False{} : Bool}
  {Rd.left.round(ws, Rd.left.more(Rd.left.at(False{}, ws, RR.World{rw, here, listing, locks}), rs))
    == Rel.remove.next(ws, RR.World{rw, here, listing, List.append(&2, W.Reply, locks, rs)}) : RR.Next}

def going_step(ws, rw, here, listing, locks, rs, r):
  match ws:
    case Rel.Own{}:
      +all = List.append(&2, W.Reply, locks, rs)
      +new : RR.World = RR.World{rw, here, listing, all}
      +at = Rd.left.at(False{}, Rel.Own{}, RR.World{rw, here, listing, locks})
      %Equal.sym(Bool, R.refuses(RP.plan(rw)), False{}, r)
        : {Rd.left.round(Rel.Own{}, Rd.left.more(at, rs)) == RR.next.made(_, new) : RR.Next}
      {==}
    case Rel.Inside{+root}:
      +all = List.append(&2, W.Reply, locks, rs)
      +new : RR.World = RR.World{rw, here, listing, all}
      +at = Rd.left.at(False{}, Rel.Inside{root}, RR.World{rw, here, listing, locks})
      +edit = Rel.remove.edit(root, rw)
      +lg = Rel.ledgers(root, edit, RP.left(rw), RR.ledger.was(rw))
      %Equal.sym(Bool, Rel.remove.stops(Rel.Inside{root}, rw), False{}, r)
        : {Rd.left.round(Rel.Inside{root}, Rd.left.more(at, rs)) == Rel.remove.next.made(_, root, new) : RR.Next}
      %Equal.sym(Rel.Lock, Rd.heard(Rel.lock.of(lg, root, locks), rs), Rel.lock.of(lg, root, all),
        Rounds.lock_heard(lg, root, locks, rs))
        : {Rd.left.round(Rel.Inside{root}, Rd.Relocking{edit, _}) == Rel.remove.next.made(False{}, root, new)
          : RR.Next}
      %Equal.sym(List<&2, String>, Rel.remove.still(root, rw), [],
        none_stops(R.refuses(RP.plan(rw)), Rel.remove.still(root, rw), r))
        : {Rd.left.round(Rel.Inside{root}, Rd.Relocking{edit, Rel.lock.of(lg, root, all)})
          == RR.next.asks(R.asks(Rel.lock.step(Rel.remove.lock(root, new))),
            _u => Rel.remove.unless(_, Rel.remove.joined(root, new))) : RR.Next}
      {==}

# LAW: whether it is refused or not
law either_step:
  for refused: Bool
  for +ws: Rel.Ws
  for +rw: RP.World
  for +here: String
  for +listing: W.Listing
  for +locks: List<&2, W.Reply>
  for +rs: List<&2, W.Reply>
  for +r: {Rel.remove.stops(ws, rw) == refused : Bool}
  {Rd.left.round(ws, Rd.left.more(Rd.left.at(refused, ws, RR.World{rw, here, listing, locks}), rs))
    == Rel.remove.next(ws, RR.World{rw, here, listing, List.append(&2, W.Reply, locks, rs)}) : RR.Next}

def either_step(refused, ws, rw, here, listing, locks, rs, r):
  match refused:
    case True{}:
      +all = List.append(&2, W.Reply, locks, rs)
      %refused_step(ws, RR.World{rw, here, listing, all}, r)
        : {RR.Planned{Rel.remove.planned(ws, RR.World{rw, here, listing, locks})} == _ : RR.Next}
      Equal.cong(P.Plan, RR.Next, pl => RR.Planned{pl}, Rel.remove.planned(ws, RR.World{rw, here, listing, locks}),
        Rel.remove.planned(ws, RR.World{rw, here, listing, all}), refused_left(ws, rw, here, listing, locks, all, r))
    case False{}:
      going_step(ws, rw, here, listing, locks, rs, r)

def Laws.remove_round_is_step(ws, world, rs):
  match world:
    case RR.World{+rw, +here, +listing, +locks}:
      either_step(Rel.remove.stops(ws, rw), ws, rw, here, listing, locks, rs, {==})

# LAW: an upgrade's plan, made over any World, writes the lock of that World
law upgraded_lock:
  for +nx: Up.Next
  for now: W.World
  {P.put.plan(Al.upgraded(nx, now), P.lockfile()) == P.put.plan(P.plan(now), P.lockfile()) : P.Wrote}

def upgraded_lock(nx, now):
  match now:
    case W.World{+args, +ledger, +listing, +rs, +ups}:
      +mine = W.next(args, ledger, ups)
      +world : W.World = W.World{args, ledger, listing, rs, ups}
      +js = W.judged.of(mine, rs)
      +doc = P.decide(W.inputs(world))
      Equal.trans(P.Wrote, P.put.plan(Al.upgraded(nx, world), P.lockfile()), D1.put.doc(doc),
        P.put.plan(P.plan(world), P.lockfile()), M2.made_put(nx, P.fetched(W.replies.of(mine, rs)), js, doc),
        Equal.sym(P.Wrote, P.put.plan(P.plan(world), P.lockfile()), D1.put.doc(doc), M2.put_decides(world)))

# LAW: the files an upgrade rewrote and the ledgers it writes back leave that
# lock as it is
law moved_lock:
  for w2: W.World
  for +ss: List<&2, Upg.Swap>
  for +book: Book.Book
  for +spec: Ws.Spec
  for +fs: List<&2, J.Found>
  for +lock: String
  for +fl: List<&2, K.Source>
  for +now: W.World
  {P.put.plan(Al.rejoined(U.Up{w2, Mv.edits(ss, fl)}, U.Back{book, spec, fs, lock}, now),
    P.lockfile()) == P.put.plan(P.plan(now), P.lockfile()) : P.Wrote}

def moved_lock(w2, ss, book, spec, fs, lock, fl, now):
  match w2:
    case W.World{+args, +ledger, +listing, +rs, +ups}:
      +after : W.World = W.World{args, ledger, listing, rs, ups}
      +pl = Al.upgraded(W.next(args, ledger, ups), now)
      +ws = U.writes(U.Back{book, spec, fs, lock}, P.ledger.next(after))
      +eds = Mv.edits(ss, fl)
      Equal.trans(P.Wrote, P.put.plan(U.edits.put(R.refuses(pl), eds, U.plan.back(pl, ws)), P.lockfile()),
        P.put.plan(U.plan.back(pl, ws), P.lockfile()), P.put.plan(P.plan(now), P.lockfile()),
        Joint.edits_put_lock(R.refuses(pl), eds, U.plan.back(pl, ws), Joint.edits_miss(ss, fl)),
        Equal.trans(P.Wrote, P.put.plan(U.plan.back(pl, ws), P.lockfile()), P.put.plan(pl, P.lockfile()),
          P.put.plan(P.plan(now), P.lockfile()),
          Joint.up_lock_plan(pl, ws, Joint.joint_miss(P.ledger.next(after), book, spec, fs)),
          upgraded_lock(W.next(args, ledger, ups), now)))

def Laws.upgrade_writes_plain_lock(back, world, now):
  match back:
    case U.Alone{}:
      match world:
        case W.World{+args, +ledger, _listing, _rs, +ups}:
          upgraded_lock(W.next(args, ledger, ups), now)
    case U.Back{+book, +spec, +fs, +lock}:
      +w2 = U.up.world(U.up.of(book, fs, lock, world))
      +moved = U.felt(U.moves.up(world), U.keep([], book, fs, lock, world))
      +ss = Mv.swaps(U.cascaded(moved, book, fs, lock, world))
      moved_lock(w2, ss, book, spec, fs, lock, Mv.after(moved, U.files.of(world)), now)

# LAW: what a made plan leaves at a path other than the lock's is what the
# upgrade writes there, whatever the lock holds and whatever is laid
law rest_same:
  for +nx: Up.Next
  for +cs: List<&2, String>
  for +ds: List<&2, String>
  for +js: List<&2, W.Judged>
  for +ks: List<&2, W.Judged>
  for +one: String
  for +two: String
  for +at: String
  for +other: {String.eq(P.lockfile(), at) == False{} : Bool}
  {P.put.plan(P.made(nx, cs, js, P.Doc{one}), at) == P.put.plan(P.made(nx, ds, ks, P.Doc{two}), at) : P.Wrote}

# what an upgrade writes around a lock with this text
def around(+nx: Up.Next, +text: String) -> List<&2, P.Effect>:
  P.edits.of(Up.next.edits(nx), P.edits.of(Up.edit.sources(Up.next.found(nx), Up.next.swaps(nx)),
    P.drops.of(Up.next.drops(nx), [P.Write{P.lockfile(), text}])))

# LAW: files written ahead of others leave at a path what they would ahead of
# any that leave the same there
law edits_same:
  for es: List<&2, Up.Edit>
  for +xs: List<&2, P.Effect>
  for +ys: List<&2, P.Effect>
  for +at: String
  for e: {P.put.in(xs, at) == P.put.in(ys, at) : P.Wrote}
  {P.put.in(P.edits.of(es, xs), at) == P.put.in(P.edits.of(es, ys), at) : P.Wrote}

def edits_same(es, xs, ys, at, e):
  match es:
    case []:
      e
    case Up.Edit{+to, +text} <> +tl:
      Equal.cong(P.Wrote, P.Wrote, w => P.put.one(P.Write{to, text}, at, w), P.put.in(P.edits.of(tl, xs), at),
        P.put.in(P.edits.of(tl, ys), at), edits_same(tl, xs, ys, at, e))

# LAW: a lock is not written at another path
law lock_elsewhere:
  for +text: String
  for +at: String
  for other: {String.eq(P.lockfile(), at) == False{} : Bool}
  {P.put.in([P.Write{P.lockfile(), text}], at) == P.Kept{} : P.Wrote}

def lock_elsewhere(text, at, other):
  Equal.cong(Bool, P.Wrote, b => Bool.pick(P.Wrote, b, P.Put{text}, P.Kept{}), String.eq(P.lockfile(), at), False{},
    other)

# LAW: so what is around it is the same around any
law around_same:
  for +nx: Up.Next
  for +one: String
  for +two: String
  for +at: String
  for +other: {String.eq(P.lockfile(), at) == False{} : Bool}
  {P.put.in(around(nx, one), at) == P.put.in(around(nx, two), at) : P.Wrote}

def around_same(nx, one, two, at, other):
  +ds = Up.next.drops(nx)
  +first : List<&2, P.Effect> = [P.Write{P.lockfile(), one}]
  +second : List<&2, P.Effect> = [P.Write{P.lockfile(), two}]
  +ss = Up.edit.sources(Up.next.found(nx), Up.next.swaps(nx))
  edits_same(Up.next.edits(nx), P.edits.of(ss, P.drops.of(ds, first)), P.edits.of(ss, P.drops.of(ds, second)), at,
    edits_same(ss, P.drops.of(ds, first), P.drops.of(ds, second), at,
      Equal.trans(P.Wrote, P.put.in(P.drops.of(ds, first), at), P.Kept{}, P.put.in(P.drops.of(ds, second), at),
        Equal.trans(P.Wrote, P.put.in(P.drops.of(ds, first), at), P.put.in(first, at), P.Kept{},
          M2.drops_put(ds, first, at), lock_elsewhere(one, at, other)),
        Equal.sym(P.Wrote, P.put.in(P.drops.of(ds, second), at), P.Kept{},
          Equal.trans(P.Wrote, P.put.in(P.drops.of(ds, second), at), P.put.in(second, at), P.Kept{},
            M2.drops_put(ds, second, at), lock_elsewhere(two, at, other))))))

def rest_same(nx, cs, ds, js, ks, one, two, at, other):
  Equal.trans(P.Wrote, P.put.plan(P.made(nx, cs, js, P.Doc{one}), at), P.put.in(around(nx, one), at),
    P.put.plan(P.made(nx, ds, ks, P.Doc{two}), at), M2.made_edits(nx, cs, js, one, at),
    Equal.trans(P.Wrote, P.put.in(around(nx, one), at), P.put.in(around(nx, two), at),
      P.put.plan(P.made(nx, ds, ks, P.Doc{two}), at), around_same(nx, one, two, at, other),
      Equal.sym(P.Wrote, P.put.plan(P.made(nx, ds, ks, P.Doc{two}), at), P.put.in(around(nx, two), at),
        M2.made_edits(nx, ds, ks, two, at))))

# LAW: so an upgrade writes the same there over any lock that is made
law made_rest:
  for doc: P.Doc
  for +nx: Up.Next
  for +mine: Up.Next
  for +fs: List<&2, String>
  for +gs: List<&2, String>
  for +js: List<&2, W.Judged>
  for +ks: List<&2, W.Judged>
  for +cs: List<&2, String>
  for +ls: List<&2, W.Judged>
  for +said: String
  for made: {R.refuses(P.made(mine, gs, ks, doc)) == False{} : Bool}
  for +at: String
  for +other: {String.eq(P.lockfile(), at) == False{} : Bool}
  {P.put.plan(P.made(nx, fs, js, doc), at) == P.put.plan(P.made(nx, cs, ls, P.Doc{said}), at) : P.Wrote}

def made_rest(doc, nx, mine, fs, gs, js, ks, cs, ls, said, made, at, other):
  match doc:
    case P.Doc{+text}:
      rest_same(nx, fs, cs, js, ls, text, said, at, other)
    case P.Stop{+why}:
      Eq.bit.absurd2(&2, {P.put.plan(P.made(nx, fs, js, P.Stop{why}), at)
        == P.put.plan(P.made(nx, cs, ls, P.Doc{said}), at) : P.Wrote}, made)

def Laws.upgrade_writes_the_rest(args, ledger, _listing, _rs, ups, now, said, cs, js, made, at, other):
  match now:
    case W.World{+nargs, +nledger, +nlisting, +nrs, +nups}:
      +mine = W.next(nargs, nledger, nups)
      +fs = P.fetched(W.replies.of(mine, nrs))
      +ks = W.judged.of(mine, nrs)
      made_rest(P.decide(W.inputs.of(mine, nlisting, nrs)), W.next(args, ledger, ups), mine, fs, fs, ks, ks, cs, js,
        said, made, at, other)

def Laws.upgrade_refused_writes_nothing(_from, _now, _pl):
  {==}
