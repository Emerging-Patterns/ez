# proofs of laws/DependencyNameChosen.bend
import Base
import ../src/check/eq.bend as Eq
import ../src/pkg/pkg.bend as K
import ../src/ledger/manifest.bend as M
import ../src/ledger/render.bend as Rend
import ../src/add/world.bend as A
import ../src/add/plan.bend as AP
import ../src/add/hub.bend as H
import ../src/ez/named.bend as Named
import ../laws/DependencyNameChosen.bend as Laws
import ./lemmas/AddPlanEffects.bend as M1
import ./lemmas/BareKeyDots.bend as M2
import ./lemmas/LockPlannerFacts.bend as M3
import ./lemmas/PlanEffectFacts.bend as M4
import ./lemmas/PlannerStages.bend as M5

def Laws.add_records_named(w, ok):
  Equal.cong(M.Dep, String, d => M.dep.name(d), AP.added(w),
    AP.dep.of(M3.wh(AP.walked(w)), M4.wr(AP.walked(w)), w), M1.added_ok(w, ok))

law named_walk:
  for k: K.Walked
  for +w: A.World
  for e: {False{} == String.is_empty(AP.why(w)) : Bool}
  {M3.win(AP.outcome.walk(k, w)) == False{} : Bool}

def named_walk(k, w, e):
  match k:
    case K.Walked{+h, +r, _fs, _ss}:
      %e : {M3.win(AP.outcome.name(_,
        Rend.renderable(Rend.add.keep(A.manifest.of(A.read(w)), AP.dep.of(h, r, w))), w))
        == False{} : Bool}
      {==}
    case K.Asks{_at}:
      {==}
    case K.Refused{_why}:
      {==}

# LAW: a name `Named.why.as` objects to loses, whatever the entry lookup and
# the walk
law named_loses:
  for g: Maybe<&2, String>
  for k: K.Walked
  for +w: A.World
  for e: {False{} == String.is_empty(AP.why(w)) : Bool}
  {M3.win(AP.outcome.entry(g, k, w)) == False{} : Bool}

def named_loses(g, k, w, e):
  match g:
    case None{}:
      {==}
    case Some{_t}:
      named_walk(k, w, e)

def Laws.add_refuses_named(w, why):
  M3.lose_v(AP.decide(w), w, named_loses(M3.got(w), AP.walked(w), w, why))

# The key is the one `dep.of` records, whatever the World.
def Laws.add_named_key(_w):
  {==}

# LAW: a pick between two texts that are not empty is not empty
law pick_full:
  for c: Bool
  for +x: String
  for +y: String
  for ex: {False{} == String.is_empty(x) : Bool}
  for ey: {False{} == String.is_empty(y) : Bool}
  {False{} == String.is_empty(Bool.pick(String, c, x, y)) : Bool}

def pick_full(c, _x, _y, ex, ey):
  match c:
    case True{}:
      ex
    case False{}:
      ey

# LAW: a refusal the ledger decides stops the add
law hearly_false:
  for b: Bool
  for +why: String
  for +w: A.World
  for e: {False{} == b : Bool}
  {M5.hstops(H.decide.early(b, why, w)) == True{} : Bool}

def hearly_false(b, why, w, e):
  match b:
    case True{}:
      Eq.bit.absurd(&2, {M5.hstops(H.decide.early(True{}, why, w)) == True{} : Bool}, e)
    case False{}:
      {==}

def Laws.add_named_refuses_clash(w, why):
  M5.hstops_refuses(H.decide(w), w,
    M5.hread_stops(A.read(w), w,
      hearly_false(String.is_empty(H.early(w)), H.early(w), w,
        pick_full(Bool.or(String.is_empty(A.ref(w)), String.is_empty(A.entry.arg(w))),
          Named.hub.why(A.deps(w), H.key(w), A.target(w), A.rename(w)),
          "ez: " ++ A.target(w) ++ " takes no ref; the word after it is the entry, " ++
            "and there is only one", why, {==}))))

# named: a walk from the end of a text has passed a slash once it has passed
# the one in front of `n`, and nothing to its left changes that. The name laws
# rewrite the one `String.eq` each branch turns on.

# LAW: past the slash in front of a slashless `n`, the walk has seen a slash
# and kept `n`, whatever is to the left of it
law last_after:
  for p: String
  for +n: String
  for e: {Named.Seen{False{}, n} == Named.last(n) : Named.Seen}
  {Named.last(p ++ ("/" ++ n)) == Named.Seen{True{}, n} : Named.Seen}

def last_after(p, n, e):
  match p:
    case SNil{}:
      %e : {Named.last.step('/', _) == Named.Seen{True{}, n} : Named.Seen}
      {==}
    case SCon{+h, +t}:
      %Equal.sym(Named.Seen, Named.last(t ++ ("/" ++ n)), Named.Seen{True{}, n},
        last_after(t, n, e)) :
        {Named.last.step(h, _) == Named.Seen{True{}, n} : Named.Seen}
      {==}

def Laws.leaf_is_last(p, n, e):
  Equal.cong(Named.Seen, String, Named.leaf.of,
    Named.last(p ++ ("/" ++ n)), Named.Seen{True{}, n}, last_after(p, n, e))

def Laws.own_package(pkg, fresh, e):
  %e : {Bool.pick(String, _, pkg, fresh) == pkg : String}
  {==}

def Laws.own_invalid(pkg, fresh, e):
  %e : {Bool.pick(String, _, pkg, fresh) == fresh : String}
  {==}

def Laws.name_keeps(n, _h, _en, url, _rev, _tag, _root, _nar, _vend, t, pkg, fresh):
  %Equal.sym(Bool, String.eq(url, url), True{}, Eq.string_eq_self(url)) :
    {Named.had.at(_, n, Named.had(t, url, Named.own(pkg, fresh))) == n : String}
  {==}

def Laws.clash_same(n, _h, _en, url, rev, tag, root, nar, vend, t):
  %Equal.sym(Bool, String.eq(n, n), True{}, Eq.string_eq_self(n)) :
    {Named.clash.at(_, M.Git{url, rev, tag, root, nar, vend}, url,
      Named.clash(t, n, url)) == False{} : Bool}
  %Equal.sym(Bool, String.eq(url, url), True{}, Eq.string_eq_self(url)) :
    {Bool.not(_) == False{} : Bool}
  {==}

# LAW: a name held first by another git source clashes
law clash_first:
  for +n: String
  for h: String
  for en: String
  for u: String
  for +url: String
  for rev: String
  for tag: String
  for root: String
  for nar: String
  for vend: Bool
  for t: List<&2, M.Dep>
  for ne: {False{} == String.eq(u, url) : Bool}
  {Named.clash(M.Dep{n, h, en, M.Git{u, rev, tag, root, nar, vend}} <> t, n,
    url) == True{} : Bool}

def clash_first(n, _h, _en, u, url, rev, tag, root, nar, vend, t, ne):
  %Equal.sym(Bool, String.eq(n, n), True{}, Eq.string_eq_self(n)) :
    {Named.clash.at(_, M.Git{u, rev, tag, root, nar, vend}, url,
      Named.clash(t, n, url)) == True{} : Bool}
  %ne : {Bool.not(_) == True{} : Bool}
  {==}

def Laws.clash_other(n, h, en, u, url, rev, tag, root, nar, vend, t, ne):
  clash_first(n, h, en, u, url, rev, tag, root, nar, vend, t, ne)

def Laws.clash_hub(n, _h, _en, url, t):
  %Equal.sym(Bool, String.eq(n, n), True{}, Eq.string_eq_self(n)) :
    {Named.clash.at(_, M.Hub{""}, url, Named.clash(t, n, url)) == True{} : Bool}
  {==}

# LAW: a given `--rename` is the name
law as_rename:
  for ds: List<&2, M.Dep>
  for +url: String
  for +rename: String
  for +pkg: String
  for +fresh: String
  for e: {False{} == String.is_empty(rename) : Bool}
  {Named.as(ds, url, rename, pkg, fresh) == rename : String}

def as_rename(ds, url, rename, pkg, fresh, e):
  %e : {Bool.pick(String, _, Named.name(ds, url, pkg, fresh), rename) == rename
    : String}
  {==}

def Laws.rename_wins(ds, url, rename, pkg, fresh, e):
  as_rename(ds, url, rename, pkg, fresh, e)

def Laws.rename_dotted(a, b):
  %M4.nonempty_app(a, '.', b) :
    {Bool.or(_, Named.bare(a ++ ("." ++ b))) == False{} : Bool}
  M2.bare_dot(a, b)

def Laws.names_hold_source(n, _h, _en, url, _rev, _tag, _root, _nar, _vend, t):
  %Equal.sym(Bool, String.eq(url, url), True{}, Eq.string_eq_self(url))
    : {Named.names.put(_, n, Named.names(t, url)) == n <> Named.names(t, url) : List<&2, String>}
  {==}

def Laws.names_skip_other(n, _h, _en, _s, url, t, ne):
  %ne : {Named.names.put(_, n, Named.names(t, url)) == Named.names(t, url) : List<&2, String>}
  {==}

def Laws.open_refused(ds, name, url, rev, entry, several):
  %several : {False{} == String.is_empty(Bool.pick(String, _, Named.open.why(url, Named.names(ds, url)),
    Bool.pick(String, String.is_empty(Named.held(ds, name, url, rev, entry)), Named.why(ds, name, url, ""),
      Named.held.why(url ++ " at " ++ rev, Named.held(ds, name, url, rev, entry), name)))) : Bool}
  {==}

# LAW: a name another entry holds this commit under is the one found
law held_first:
  for +n: String
  for +h: String
  for +en: String
  for +url: String
  for +rev: String
  for +tag: String
  for +root: String
  for +nar: String
  for +vend: Bool
  for +t: List<&2, M.Dep>
  for +name: String
  for at: {False{} == String.is_empty(rev) : Bool}
  for ne: {False{} == String.eq(n, name) : Bool}
  {n == Named.held(M.Dep{n, h, en, M.Git{url, rev, tag, root, nar, vend}} <> t, name, url, rev, en) : String}

def held_first(n, _h, en, url, rev, _tag, _root, _nar, _vend, t, name, at, ne):
  %ne : {n == Named.had.at(Bool.and(Bool.not(_), Bool.and(String.eq(en, en), Bool.and(
    Bool.not(String.is_empty(rev)), Bool.and(String.eq(url, url), String.eq(rev, rev))))), n,
    Named.held(t, name, url, rev, en)) : String}
  %at : {n == Named.had.at(Bool.and(String.eq(en, en), Bool.and(Bool.not(_),
    Bool.and(String.eq(url, url), String.eq(rev, rev)))), n, Named.held(t, name, url, rev, en)) : String}
  %Equal.sym(Bool, String.eq(en, en), True{}, Eq.string_eq_self(en))
    : {n == Named.had.at(Bool.and(_, Bool.and(String.eq(url, url), String.eq(rev, rev))), n,
      Named.held(t, name, url, rev, en)) : String}
  %Equal.sym(Bool, String.eq(url, url), True{}, Eq.string_eq_self(url))
    : {n == Named.had.at(Bool.and(_, String.eq(rev, rev)), n, Named.held(t, name, url, rev, en)) : String}
  %Equal.sym(Bool, String.eq(rev, rev), True{}, Eq.string_eq_self(rev))
    : {n == Named.had.at(_, n, Named.held(t, name, url, rev, en)) : String}
  {==}

# LAW: a reason that turns on a name found is given when one is
law held_full:
  for +old: String
  for +n: String
  for +free: String
  for +why: String
  for found: {n == old : String}
  for full: {False{} == String.is_empty(n) : Bool}
  for said: {False{} == String.is_empty(why) : Bool}
  {False{} == String.is_empty(Bool.pick(String, String.is_empty(old), free, why)) : Bool}

def held_full(_old, _n, free, why, found, full, said):
  %found : {False{} == String.is_empty(Bool.pick(String, String.is_empty(_), free, why)) : Bool}
  %full : {False{} == String.is_empty(Bool.pick(String, _, free, why)) : Bool}
  said

def Laws.same_commit_refused(n, h, en, url, rev, tag, root, nar, vend, t, name, rename, full, at, ne):
  +ds : List<&2, M.Dep> = M.Dep{n, h, en, M.Git{url, rev, tag, root, nar, vend}} <> t
  +old = Named.held(ds, name, url, rev, en)
  +said = Named.held.why(url ++ " at " ++ rev, old, name)
  pick_full(Named.renamed.ok(rename),
    Bool.pick(String, Named.open(Named.names(ds, url), rename), Named.open.why(url, Named.names(ds, url)),
      Bool.pick(String, String.is_empty(old), Named.why(ds, name, url, rename), said)),
    "ez: --rename " ++ rename ++ " is not a TOML bare key " ++ "(letters, digits, `-` and `_`)",
    pick_full(Named.open(Named.names(ds, url), rename), Named.open.why(url, Named.names(ds, url)),
      Bool.pick(String, String.is_empty(old), Named.why(ds, name, url, rename), said), {==},
      held_full(old, n, Named.why(ds, name, url, rename), said,
        held_first(n, h, en, url, rev, tag, root, nar, vend, t, name, at, ne), full, {==})),
    {==})

# LAW: a bare key is not empty
law bare_full:
  for text: String
  for key: {True{} == Named.bare(text) : Bool}
  {False{} == String.is_empty(text) : Bool}

def bare_full(text, key):
  match text:
    case SNil{}:
      Eq.bit.absurd(&2, {False{} == String.is_empty("") : Bool}, Equal.sym(Bool, True{}, False{}, key))
    case SCon{_c, _t}:
      {==}

# LAW: a name `--rename` asks for is the add's to take, whatever has it, when
# no workspace member does
law taken_free:
  for +clash: Bool
  for +name: String
  for +rename: String
  for full: {False{} == String.is_empty(rename) : Bool}
  {Named.taken.why(False{}, clash, name, rename) == "" : String}

def taken_free(clash, name, rename, full):
  %full : {Bool.pick(String, Bool.and(_, clash), "ez: ez.toml already has a deps." ++ name ++
    " from another source; put this one in its " ++ "place with --rename " ++ name ++
    ", or give --rename a new name to keep both", "") == "" : String}
  {==}

# LAW: what is said of a name a workspace member has is not empty
law taken_member:
  for member: Bool
  for +clash: Bool
  for +name: String
  for +rename: String
  for held: {True{} == member : Bool}
  {False{} == String.is_empty(Named.taken.why(member, clash, name, rename)) : Bool}

def taken_member(_member, clash, name, rename, held):
  %held : {False{} == String.is_empty(Named.taken.why(_, clash, name, rename)) : Bool}
  {==}

# LAW: nor of one another source has, when `--rename` does not ask for it
law taken_clash:
  for member: Bool
  for clash: Bool
  for +name: String
  for other: {True{} == clash : Bool}
  {False{} == String.is_empty(Named.taken.why(member, clash, name, "")) : Bool}

def taken_clash(member, _clash, name, other):
  match member:
    case True{}:
      {==}
    case False{}:
      %other : {False{} == String.is_empty(Named.taken.why(False{}, _, name, "")) : Bool}
      {==}

def Laws.rename_takes_another_commit(ds, rename, url, rev, entry, key, other, free):
  +full : {False{} == String.is_empty(rename) : Bool} = bare_full(rename, key)
  +all = Named.names(ds, url)
  +bad = "ez: --rename " ++ rename ++ " is not a TOML bare key " ++ "(letters, digits, `-` and `_`)"
  +old = Named.held(ds, rename, url, rev, entry)
  +taken = Named.taken.why(Named.member(ds, rename), Named.clash(ds, rename, url), rename, rename)
  %full : {Bool.pick(String, Bool.or(_, Named.bare(rename)), Bool.pick(String, Bool.and(_, Named.many(all)),
    Named.open.why(url, all), Bool.pick(String, String.is_empty(old), Bool.pick(String, _,
      "ez: " ++ url ++ " has no name to record it under", taken), Named.held.why(url ++ " at " ++ rev, old, rename))), bad)
    == "" : String}
  %key : {Bool.pick(String, _, Bool.pick(String, String.is_empty(old), taken,
    Named.held.why(url ++ " at " ++ rev, old, rename)), bad) == "" : String}
  %other : {Bool.pick(String, String.is_empty(_), taken, Named.held.why(url ++ " at " ++ rev, _, rename)) == "" : String}
  %free : {Named.taken.why(_, Named.clash(ds, rename, url), rename, rename) == "" : String}
  taken_free(Named.clash(ds, rename, url), rename, rename, full)

# LAW: a refusal further on is one whatever is asked before it, when what is
# said before it is not empty
law pick_said:
  for hit: Bool
  for +first: String
  for +rest: String
  for said: {False{} == String.is_empty(first) : Bool}
  for full: {False{} == String.is_empty(rest) : Bool}
  {False{} == String.is_empty(Bool.pick(String, hit, first, rest)) : Bool}

def pick_said(hit, _first, _rest, said, full):
  match hit:
    case True{}:
      said
    case False{}:
      full

# LAW: a name that is not the add's to take is refused, whatever else is said
law why_as_taken:
  for +ds: List<&2, M.Dep>
  for +name: String
  for +url: String
  for +rev: String
  for +entry: String
  for +rename: String
  for +full: {False{} == String.is_empty(Named.taken.why(Named.member(ds, name), Named.clash(ds, name, url),
    name, rename)) : Bool}
  {False{} == String.is_empty(Named.why.as(ds, name, url, rev, entry, rename)) : Bool}

def why_as_taken(ds, name, url, rev, entry, rename, full):
  +all = Named.names(ds, url)
  +old = Named.held(ds, name, url, rev, entry)
  +taken = Named.taken.why(Named.member(ds, name), Named.clash(ds, name, url), name, rename)
  +why = Named.why(ds, name, url, rename)
  +said = Named.held.why(url ++ " at " ++ rev, old, name)
  pick_full(Named.renamed.ok(rename),
    Bool.pick(String, Named.open(all, rename), Named.open.why(url, all),
      Bool.pick(String, String.is_empty(old), why, said)),
    "ez: --rename " ++ rename ++ " is not a TOML bare key " ++ "(letters, digits, `-` and `_`)",
    pick_full(Named.open(all, rename), Named.open.why(url, all), Bool.pick(String, String.is_empty(old), why, said),
      {==}, pick_said(String.is_empty(old), why, said, pick_said(String.is_empty(name),
        "ez: " ++ url ++ " has no name to record it under", taken, {==}, full), {==})),
    {==})

def Laws.other_source_refused(ds, name, url, rev, entry, clash):
  why_as_taken(ds, name, url, rev, entry, "",
    taken_clash(Named.member(ds, name), Named.clash(ds, name, url), name, clash))

def Laws.member_refused(ds, name, url, rev, entry, rename, held):
  why_as_taken(ds, name, url, rev, entry, rename,
    taken_member(Named.member(ds, name), Named.clash(ds, name, url), name, rename, held))

def Laws.hub_rename_wins(ds, part, rename, e):
  %e : {Bool.pick(String, _, Bool.pick(String, String.is_empty(Named.hub.had(ds, part)), part,
    Named.hub.had(ds, part)), rename) == rename : String}
  {==}

def Laws.hub_key_keeps(n, _h, _en, nv, t, e):
  %Equal.sym(Bool, String.eq(Named.hub.part(nv), Named.hub.part(nv)), True{},
    Eq.string_eq_self(Named.hub.part(nv)))
    : {Bool.pick(String, True{}, Bool.pick(String,
      String.is_empty(Named.had.at(_, n, Named.hub.had(t, Named.hub.part(nv)))),
      Named.hub.part(nv), Named.had.at(_, n, Named.hub.had(t, Named.hub.part(nv)))), "")
      == n : String}
  %e : {Bool.pick(String, _, Named.hub.part(nv), n) == n : String}
  {==}

def Laws.hub_key_fresh(_part):
  {==}

def Laws.hub_clash_git(k, _h, _en, _url, _rev, _tag, _root, _nar, _vend, t, part):
  %Equal.sym(Bool, String.eq(k, k), True{}, Eq.string_eq_self(k))
    : {Named.hub.clash.at(_, M.Git{_url, _rev, _tag, _root, _nar, _vend}, part,
      Named.hub.clash(t, k, part)) == True{} : Bool}
  {==}

def Laws.hub_names_hold_part(n, _h, _en, nv, t):
  %Equal.sym(Bool, String.eq(Named.hub.part(nv), Named.hub.part(nv)), True{},
    Eq.string_eq_self(Named.hub.part(nv)))
    : {Named.names.put(_, n, Named.hub.names(t, Named.hub.part(nv))) == n <> Named.hub.names(t, Named.hub.part(nv))
      : List<&2, String>}
  {==}

def Laws.hub_names_skip_other(n, _h, _en, _s, part, t, ne):
  %ne : {Named.names.put(_, n, Named.hub.names(t, part)) == Named.hub.names(t, part) : List<&2, String>}
  {==}

# LAW: why a hub package is refused, once its name is a key and it is known
# which version it replaces
law hub_open_full:
  for open: Bool
  for +what: String
  for +all: List<&2, String>
  for +rest: String
  for e: {True{} == open : Bool}
  {False{} == String.is_empty(Bool.pick(String, open, Named.open.why(what, all), rest)) : Bool}

def hub_open_full(open, _what, _all, _rest, e):
  match open:
    case True{}:
      {==}
    case False{}:
      Eq.bit.absurd(&2, {False{} == String.is_empty(_rest) : Bool}, Equal.sym(Bool, True{}, False{}, e))

# what is said of a key that is not the add's to take, or nothing
def hub_taken_why(+ds: List<&2, M.Dep>, +name: String, +nv: String, +rename: String) -> String:
  Named.taken.why(Named.member(ds, name), Named.hub.clash(ds, name, Named.hub.part(nv)), name, rename)

def Laws.hub_open_refused(ds, name, nv, several):
  +old = Named.hub.held(ds, name, nv)
  hub_open_full(Named.many(Named.hub.names(ds, Named.hub.part(nv))), Named.hub.part(nv),
    Named.hub.names(ds, Named.hub.part(nv)),
    Bool.pick(String, String.is_empty(old), hub_taken_why(ds, name, nv, ""), Named.held.why(nv, old, name)), several)

# LAW: a name another entry holds this version under is the one found
law hub_held_first:
  for +n: String
  for +h: String
  for +en: String
  for +nv: String
  for +t: List<&2, M.Dep>
  for +name: String
  for ne: {False{} == String.eq(n, name) : Bool}
  {n == Named.hub.held(M.Dep{n, h, en, M.Hub{nv}} <> t, name, nv) : String}

def hub_held_first(n, _h, _en, nv, t, name, ne):
  %ne : {n == Named.had.at(Bool.and(Bool.not(_), String.eq(nv, nv)), n, Named.hub.held(t, name, nv)) : String}
  %Equal.sym(Bool, String.eq(nv, nv), True{}, Eq.string_eq_self(nv))
    : {n == Named.had.at(_, n, Named.hub.held(t, name, nv)) : String}
  {==}

def Laws.same_version_refused(n, h, en, nv, t, name, rename, full, ne):
  +ds : List<&2, M.Dep> = M.Dep{n, h, en, M.Hub{nv}} <> t
  +old = Named.hub.held(ds, name, nv)
  +all = Named.hub.names(ds, Named.hub.part(nv))
  pick_full(Named.renamed.ok(rename),
    Bool.pick(String, Named.open(all, rename), Named.open.why(Named.hub.part(nv), all),
      Bool.pick(String, String.is_empty(old), hub_taken_why(ds, name, nv, rename), Named.held.why(nv, old, name))),
    "ez: --rename " ++ rename ++ " is not a TOML bare key " ++ "(letters, digits, `-` and `_`)",
    pick_full(Named.open(all, rename), Named.open.why(Named.hub.part(nv), all),
      Bool.pick(String, String.is_empty(old), hub_taken_why(ds, name, nv, rename), Named.held.why(nv, old, name)), {==},
      held_full(old, n, hub_taken_why(ds, name, nv, rename), Named.held.why(nv, old, name),
        hub_held_first(n, h, en, nv, t, name, ne), full, {==})),
    {==})

def Laws.rename_takes_another_version(ds, rename, nv, key, other, free):
  +full : {False{} == String.is_empty(rename) : Bool} = bare_full(rename, key)
  +all = Named.hub.names(ds, Named.hub.part(nv))
  +bad = "ez: --rename " ++ rename ++ " is not a TOML bare key " ++ "(letters, digits, `-` and `_`)"
  +old = Named.hub.held(ds, rename, nv)
  %full : {Bool.pick(String, Bool.or(_, Named.bare(rename)), Bool.pick(String, Bool.and(_, Named.many(all)),
    Named.open.why(Named.hub.part(nv), all), Bool.pick(String, String.is_empty(old),
      hub_taken_why(ds, rename, nv, rename),
      Named.held.why(nv, old, rename))), bad) == "" : String}
  %key : {Bool.pick(String, _, Bool.pick(String, String.is_empty(old), hub_taken_why(ds, rename, nv, rename),
    Named.held.why(nv, old, rename)), bad) == "" : String}
  %other : {Bool.pick(String, String.is_empty(_), hub_taken_why(ds, rename, nv, rename),
    Named.held.why(nv, _, rename)) == ""
    : String}
  %free : {Named.taken.why(_, Named.hub.clash(ds, rename, Named.hub.part(nv)), rename, rename) == "" : String}
  taken_free(Named.hub.clash(ds, rename, Named.hub.part(nv)), rename, rename, full)

# LAW: a key that is not the add's to take is refused, whatever else is said
law hub_why_taken:
  for +ds: List<&2, M.Dep>
  for +name: String
  for +nv: String
  for +rename: String
  for +full: {False{} == String.is_empty(hub_taken_why(ds, name, nv, rename)) : Bool}
  {False{} == String.is_empty(Named.hub.why(ds, name, nv, rename)) : Bool}

def hub_why_taken(ds, name, nv, rename, full):
  +all = Named.hub.names(ds, Named.hub.part(nv))
  +old = Named.hub.held(ds, name, nv)
  +why = hub_taken_why(ds, name, nv, rename)
  +said = Named.held.why(nv, old, name)
  pick_full(Named.renamed.ok(rename),
    Bool.pick(String, Named.open(all, rename), Named.open.why(Named.hub.part(nv), all),
      Bool.pick(String, String.is_empty(old), why, said)),
    "ez: --rename " ++ rename ++ " is not a TOML bare key " ++ "(letters, digits, `-` and `_`)",
    pick_full(Named.open(all, rename), Named.open.why(Named.hub.part(nv), all),
      Bool.pick(String, String.is_empty(old), why, said), {==}, pick_said(String.is_empty(old), why, said, full, {==})),
    {==})

def Laws.hub_other_source_refused(ds, name, nv, clash):
  hub_why_taken(ds, name, nv, "",
    taken_clash(Named.member(ds, name), Named.hub.clash(ds, name, Named.hub.part(nv)), name, clash))

def Laws.hub_member_refused(ds, name, nv, rename, held):
  hub_why_taken(ds, name, nv, rename,
    taken_member(Named.member(ds, name), Named.hub.clash(ds, name, Named.hub.part(nv)), name, rename, held))
