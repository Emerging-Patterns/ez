# proofs of laws/HubAddIsNotVendored.bend
import Base
import ../src/check/eq.bend as Eq
import ../src/ledger/manifest.bend as M
import ../src/ledger/render.bend as Rend
import ../src/ledger/ignore.bend as I
import ../src/lock/plan.bend as P
import ../src/lock/world.bend as W
import ../src/git/git.bend as Git
import ../src/pkg/path.bend as Path
import ../src/add/world.bend as A
import ../src/add/gone.bend as Gone
import ../src/add/hub.bend as H
import ../laws/HubAddIsNotVendored.bend as Laws

# LAW: what a person is told lays nothing
law says_commit:
  for one: Bool
  for +a: String
  for +b: String
  {Laws.commits(Bool.pick(List<&2, P.Effect>, one, [P.Say{a}], [P.Say{a}, P.Say{b}])) == False{} : Bool}

def says_commit(one, _a, _b):
  match one:
    case True{}:
      {==}
    case False{}:
      {==}

# LAW: a removed tree lays nothing
law drops_commit:
  for gs: List<&2, String>
  for +rest: List<&2, P.Effect>
  for none: {Laws.commits(rest) == False{} : Bool}
  {Laws.commits(P.drops.of(gs, rest)) == False{} : Bool}

def drops_commit(gs, rest, none):
  match gs:
    case []:
      none
    case _hd <> tl:
      drops_commit(tl, rest, none)

# LAW: nor does `.gitignore`
law ignore_commits:
  for same: Bool
  for +next: String
  for +rest: List<&2, P.Effect>
  for none: {Laws.commits(rest) == False{} : Bool}
  {Laws.commits(H.ignore.put(same, next, rest)) == False{} : Bool}

def ignore_commits(same, _next, _rest, none):
  match same:
    case True{}:
      none
    case False{}:
      none

# LAW: the effects of a hub add lay nothing under `.ez/lib`
law effects_commit:
  for +dep: M.Dep
  for +hash: String
  for +ls: List<&2, W.Source>
  for +m: M.Manifest
  for +w: A.World
  {Laws.commits(H.effects.of(dep, hash, ls, m, w)) == False{} : Bool}

def effects_commit(dep, hash, _ls, m, w):
  +left = A.deps.of(Rend.add.keep(m, dep))
  +next = I.sync(left, A.ignore(w))
  +gs = Gone.gone(M.find(A.deps.of(m), M.dep.name(dep)), hash, left)
  +entry = M.dep.entry(dep)
  ignore_commits(String.eq(next, A.ignore(w)), next, P.drops.of(gs, H.says(hash, entry, w)),
    drops_commit(gs, H.says(hash, entry, w), says_commit(String.is_empty(entry), H.nv(w) ++ " is " ++ hash,
      Git.import.line(H.nv(w), Path.norm(entry)))))

# LAW: nor does what is left of them once it is known how the add ends
law seal_commits:
  for +es: List<&2, P.Effect>
  for outcome: P.Outcome
  for none: {Laws.commits(es) == False{} : Bool}
  {Laws.commits(P.effects(H.seal(es, outcome))) == False{} : Bool}

def seal_commits(_es, outcome, none):
  match outcome:
    case P.Success{}:
      none
    case P.Refused{_why}:
      {==}

# LAW: wherever the add's World stands
law verdict_commits:
  for v: H.Verdict
  for +w: A.World
  {Laws.commits(P.effects(H.plan.v(v, w))) == False{} : Bool}

def verdict_commits(v, w):
  match v:
    case H.Go{+hash, +fs, +ss}:
      +dep = H.dep.of(hash, fs, w)
      +m = A.manifest.of(A.read(w))
      seal_commits(H.effects.of(dep, hash, W.laid(fs, ss), m, w), H.outcome.of(hash, fs, w),
        effects_commit(dep, hash, W.laid(fs, ss), m, w))
    case H.Pending{_asks}:
      {==}
    case H.Stop{_why}:
      {==}

def Laws.hub_add_commits_nothing(w):
  verdict_commits(H.decide(w), w)

# LAW: `.gitignore` leaves what follows it removed
law ignore_removes:
  for same: Bool
  for +next: String
  for +rest: List<&2, P.Effect>
  for +hash: String
  for some: {Laws.removes(rest, hash) == True{} : Bool}
  {Laws.removes(H.ignore.put(same, next, rest), hash) == True{} : Bool}

def ignore_removes(same, _next, _rest, _hash, some):
  match same:
    case True{}:
      some
    case False{}:
      some

# LAW: a vendored entry's tree is one the add moves off
law gone_one:
  for +old: M.Dep
  for +hash: String
  for +left: List<&2, M.Dep>
  for vend: {M.source.vendor(M.source.dep(old)) == True{} : Bool}
  for moved: {String.eq(M.dep.hash(old), hash) == False{} : Bool}
  for safe: {Gone.safe(M.dep.hash(old)) == True{} : Bool}
  for none: {Gone.holds(left, M.dep.hash(old)) == False{} : Bool}
  {Gone.gone(old, hash, left) == [M.dep.hash(old)] : List<&2, String>}

def gone_one(old, hash, left, vend, moved, safe, none):
  +at = M.dep.hash(old)
  %Equal.sym(Bool, M.source.vendor(M.source.dep(old)), True{}, vend)
    : {Bool.pick(List<&2, String>, Bool.and(_, Bool.and(Bool.not(String.eq(at, hash)),
        Bool.and(Gone.safe(at), Bool.not(Gone.holds(left, at))))), [at], []) == [at] : List<&2, String>}
  %Equal.sym(Bool, String.eq(at, hash), False{}, moved)
    : {Bool.pick(List<&2, String>, Bool.and(Bool.not(_), Bool.and(Gone.safe(at), Bool.not(Gone.holds(left, at)))),
        [at], []) == [at] : List<&2, String>}
  %Equal.sym(Bool, Gone.safe(at), True{}, safe)
    : {Bool.pick(List<&2, String>, Bool.and(_, Bool.not(Gone.holds(left, at))), [at], []) == [at] : List<&2, String>}
  %Equal.sym(Bool, Gone.holds(left, at), False{}, none)
    : {Bool.pick(List<&2, String>, Bool.not(_), [at], []) == [at] : List<&2, String>}
  {==}

# LAW: a removed tree is removed
law dropped:
  for +at: String
  for +rest: List<&2, P.Effect>
  {Laws.removes(P.Drop{at} <> rest, at) == True{} : Bool}

def dropped(at, rest):
  %Equal.sym(Bool, String.eq(at, at), True{}, Eq.string_eq_self(at))
    : {Bool.or(_, Laws.removes(rest, at)) == True{} : Bool}
  {==}

def Laws.hub_add_removes_replaced_tree(dep, hash, _ls, m, w, old, was, vend, moved, safe, left):
  +ds = A.deps.of(Rend.add.keep(m, dep))
  +next = I.sync(ds, A.ignore(w))
  +says = H.says(hash, M.dep.entry(dep), w)
  +at = M.dep.hash(old)
  %Equal.sym(M.Dep, M.find(A.deps.of(m), M.dep.name(dep)), old, was)
    : {Laws.removes(H.ignore.put(String.eq(next, A.ignore(w)), next, P.drops.of(Gone.gone(_, hash, ds), says)), at)
      == True{} : Bool}
  %Equal.sym(List<&2, String>, Gone.gone(old, hash, ds), [at], gone_one(old, hash, ds, vend, moved, safe, left))
    : {Laws.removes(H.ignore.put(String.eq(next, A.ignore(w)), next, P.drops.of(_, says)), at) == True{} : Bool}
  ignore_removes(String.eq(next, A.ignore(w)), next, P.Drop{at} <> says, at, dropped(at, says))
