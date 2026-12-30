# proofs of laws/LockNamesPackagesOfTwoCommits.bend
import Base
import ../src/check/eq.bend as Eq
import ../src/check/str.bend as Str
import ../src/ledger/manifest.bend as M
import ../src/lock/lock.bend as L
import ../src/versions/beside.bend as B
import ../laws/LockNamesPackagesOfTwoCommits.bend as Laws

# ---------------------------------------------------------------------------
# booleans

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

# LAW: what follows from either side follows from an `or`
law or_either:
  for left: Bool
  for right: Bool
  for goal: Bool
  for one: {left == True{} : Bool} -> {goal == True{} : Bool}
  for two: {right == True{} : Bool} -> {goal == True{} : Bool}
  for e: {Bool.or(left, right) == True{} : Bool}
  {goal == True{} : Bool}

def or_either(left, _right, _goal, one, two, e):
  match left:
    case True{}:
      one(e)
    case False{}:
      two(e)

# LAW: a package is the one in its own directory of its own repository
law is_itself:
  for +name: String
  for +hash: String
  for +url: String
  for +rev: String
  for +tag: String
  for +root: String
  {B.is_of(B.Pack{name, hash, url, rev, tag, root}, url, root) == True{} : Bool}

def is_itself(_name, _hash, url, _rev, _tag, root):
  Str.and_true(String.eq(url, url), String.eq(root, root), Eq.string_eq_self(url), Eq.string_eq_self(root))

# LAW: and another version, with other files from another commit
law is_another:
  for +name: String
  for +ohash: String
  for +url: String
  for +orev: String
  for +tag: String
  for +root: String
  for +hash: String
  for +rev: String
  for +files: {String.eq(ohash, hash) == False{} : Bool}
  for +commits: {String.eq(orev, rev) == False{} : Bool}
  {B.is_other(B.Pack{name, ohash, url, orev, tag, root}, hash, rev) == True{} : Bool}

def is_another(_name, ohash, _url, orev, _tag, _root, hash, rev, files, commits):
  Str.and_true(Bool.not(String.eq(ohash, hash)), Bool.not(String.eq(orev, rev)),
    Equal.cong(Bool, Bool, b => Bool.not(b), String.eq(ohash, hash), False{}, files),
    Equal.cong(Bool, Bool, b => Bool.not(b), String.eq(orev, rev), False{}, commits))

# ---------------------------------------------------------------------------
# what is read

# LAW: whatever is in front of it
law read_step:
  for src: M.Source
  for +name: String
  for +hash: String
  for +left: List<&2, B.Pack>
  for +tl: List<&2, B.Pack>
  for +more: List<&2, B.Pack>
  for ih: {left == List.append(&2, B.Pack, tl, more) : List<&2, B.Pack>}
  {B.packs.put(src, name, hash, left) == List.append(&2, B.Pack, B.packs.put(src, name, hash, tl), more)
    : List<&2, B.Pack>}

def read_step(src, name, hash, left, tl, more, ih):
  match src:
    case M.Git{+url, +rev, +tag, +root, _nar, _vend}:
      Equal.cong(List<&2, B.Pack>, List<&2, B.Pack>, l => B.Pack{name, hash, url, rev, tag, root} <> l, left,
        List.append(&2, B.Pack, tl, more), ih)
    case M.Hub{_named}:
      ih
    case M.Member{_path, _named}:
      ih

def Laws.git_dependency_read(xs, name, hash, entry, url, rev, tag, root, nar, vend, ys):
  match xs:
    case []:
      {==}
    case M.Dep{+hname, +hhash, +hentry, src} <> +tl:
      +ih = Laws.git_dependency_read(tl, name, hash, entry, url, rev, tag, root, nar, vend, ys)
      +left = B.packs(List.append(&2, M.Dep, tl, M.Dep{name, hash, entry, M.Git{url, rev, tag, root, nar, vend}} <> ys))
      read_step(src, hname, hhash, left, B.packs(tl), B.Pack{name, hash, url, rev, tag, root} <> B.packs(ys), ih)

# ---------------------------------------------------------------------------
# which packages are named

# LAW: another version is found wherever it stands
law other_found:
  for ys: List<&2, B.Pack>
  for +other: String
  for +ohash: String
  for +orev: String
  for +otag: String
  for +zs: List<&2, B.Pack>
  for +url: String
  for +root: String
  for +hash: String
  for +rev: String
  for +files: {String.eq(ohash, hash) == False{} : Bool}
  for +commits: {String.eq(orev, rev) == False{} : Bool}
  {B.other(List.append(&2, B.Pack, ys, B.Pack{other, ohash, url, orev, otag, root} <> zs), url, root, hash, rev)
    == True{} : Bool}

def other_found(ys, other, ohash, orev, otag, zs, url, root, hash, rev, files, commits):
  match ys:
    case []:
      +pack : B.Pack = B.Pack{other, ohash, url, orev, otag, root}
      or_left(Bool.and(B.is_of(pack, url, root), B.is_other(pack, hash, rev)), B.other(zs, url, root, hash, rev),
        Str.and_true(B.is_of(pack, url, root), B.is_other(pack, hash, rev), is_itself(other, ohash, url, orev, otag,
          root), is_another(other, ohash, url, orev, otag, root, hash, rev, files, commits)))
    case +hd <> +tl:
      or_right(Bool.and(B.is_of(hd, url, root), B.is_other(hd, hash, rev)),
        B.other(List.append(&2, B.Pack, tl, B.Pack{other, ohash, url, orev, otag, root} <> zs), url, root, hash, rev),
        other_found(tl, other, ohash, orev, otag, zs, url, root, hash, rev, files, commits))

# LAW: a package with another version after it is one of two
law differ_in:
  for xs: List<&2, B.Pack>
  for +name: String
  for +hash: String
  for +rev: String
  for +tag: String
  for +rest: List<&2, B.Pack>
  for +url: String
  for +root: String
  for +after: {B.other(rest, url, root, hash, rev) == True{} : Bool}
  {B.differ(List.append(&2, B.Pack, xs, B.Pack{name, hash, url, rev, tag, root} <> rest), url, root) == True{} : Bool}

def differ_in(xs, name, hash, rev, tag, rest, url, root, after):
  match xs:
    case []:
      +pack : B.Pack = B.Pack{name, hash, url, rev, tag, root}
      or_left(Bool.and(B.is_of(pack, url, root), B.other(rest, url, root, hash, rev)), B.differ(rest, url, root),
        Str.and_true(B.is_of(pack, url, root), B.other(rest, url, root, hash, rev), is_itself(name, hash, url, rev, tag,
          root), after))
    case B.Pack{+hname, +hhash, +hurl, +hrev, +htag, +hroot} <> +tl:
      +all = List.append(&2, B.Pack, tl, B.Pack{name, hash, url, rev, tag, root} <> rest)
      or_right(Bool.and(B.is_of(B.Pack{hname, hhash, hurl, hrev, htag, hroot}, url, root),
        B.other(all, url, root, hhash, hrev)), B.differ(all, url, root),
        differ_in(tl, name, hash, rev, tag, rest, url, root, after))

# LAW: so two versions differ wherever they stand
law differ_found:
  for xs: List<&2, B.Pack>
  for +name: String
  for +hash: String
  for +rev: String
  for +tag: String
  for +ys: List<&2, B.Pack>
  for +other: String
  for +ohash: String
  for +orev: String
  for +otag: String
  for +zs: List<&2, B.Pack>
  for +url: String
  for +root: String
  for +files: {String.eq(ohash, hash) == False{} : Bool}
  for +commits: {String.eq(orev, rev) == False{} : Bool}
  {B.differ(List.append(&2, B.Pack, xs, B.Pack{name, hash, url, rev, tag, root}
    <> List.append(&2, B.Pack, ys, B.Pack{other, ohash, url, orev, otag, root} <> zs)), url, root) == True{} : Bool}

def differ_found(xs, name, hash, rev, tag, ys, other, ohash, orev, otag, zs, url, root, files, commits):
  +rest = List.append(&2, B.Pack, ys, B.Pack{other, ohash, url, orev, otag, root} <> zs)
  differ_in(xs, name, hash, rev, tag, rest, url, root,
    other_found(ys, other, ohash, orev, otag, zs, url, root, hash, rev, files, commits))

# LAW: one that came along is found wherever it stands
law came_found:
  for xs: List<&2, B.Pack>
  for +name: String
  for +hash: String
  for +rev: String
  for +tag: String
  for +rest: List<&2, B.Pack>
  for +url: String
  for +root: String
  for +here: {String.eq(name, hash) == True{} : Bool}
  {B.came(List.append(&2, B.Pack, xs, B.Pack{name, hash, url, rev, tag, root} <> rest), url, root) == True{} : Bool}

def came_found(xs, name, hash, rev, tag, rest, url, root, here):
  match xs:
    case []:
      +pack : B.Pack = B.Pack{name, hash, url, rev, tag, root}
      or_left(Bool.and(B.is_of(pack, url, root), Bool.not(Bool.not(String.eq(name, hash)))), B.came(rest, url, root),
        Str.and_true(B.is_of(pack, url, root), Bool.not(Bool.not(String.eq(name, hash))),
          is_itself(name, hash, url, rev, tag, root),
          Equal.cong(Bool, Bool, b => Bool.not(Bool.not(b)), String.eq(name, hash), True{}, here)))
    case +hd <> +tl:
      or_right(Bool.and(B.is_of(hd, url, root), Bool.not(B.is_own(hd))),
        B.came(List.append(&2, B.Pack, tl, B.Pack{name, hash, url, rev, tag, root} <> rest), url, root),
        came_found(tl, name, hash, rev, tag, rest, url, root, here))

# LAW: a package of a list is there
law there_found:
  for xs: List<&2, B.Pack>
  for +name: String
  for +hash: String
  for +rev: String
  for +tag: String
  for +rest: List<&2, B.Pack>
  for +url: String
  for +root: String
  {B.there(List.append(&2, B.Pack, xs, B.Pack{name, hash, url, rev, tag, root} <> rest), url, root) == True{} : Bool}

def there_found(xs, name, hash, rev, tag, rest, url, root):
  match xs:
    case []:
      or_left(B.is_of(B.Pack{name, hash, url, rev, tag, root}, url, root), B.there(rest, url, root),
        is_itself(name, hash, url, rev, tag, root))
    case +hd <> +tl:
      or_right(B.is_of(hd, url, root),
        B.there(List.append(&2, B.Pack, tl, B.Pack{name, hash, url, rev, tag, root} <> rest), url, root),
        there_found(tl, name, hash, rev, tag, rest, url, root))

# LAW: one that is there and is to be told is named, once
law named_there:
  for qs: List<&2, B.Pack>
  for +ps: List<&2, B.Pack>
  for +url: String
  for +root: String
  for +is_there: {B.there(qs, url, root) == True{} : Bool}
  for +tell: {B.is_told(ps, url, root) == True{} : Bool}
  {Laws.named(B.told(qs, ps), url, root) == True{} : Bool}

# LAW: named by a later one of it, or by this one when it is the last
law named_here:
  for later: Bool
  for +its: String
  for +at: String
  for +ps: List<&2, B.Pack>
  for +tl: List<&2, B.Pack>
  for +url: String
  for +root: String
  for +e: {B.there(tl, url, root) == later : Bool}
  for ih: {B.there(tl, url, root) == True{} : Bool} -> {Laws.named(B.told(tl, ps), url, root) == True{} : Bool}
  for +here: {Bool.or(Bool.and(String.eq(its, url), String.eq(at, root)), later) == True{} : Bool}
  for +tell: {B.is_told(ps, url, root) == True{} : Bool}
  {Laws.named(B.told.put(Bool.and(Bool.not(B.there(tl, its, at)), B.is_told(ps, its, at)), _u => B.one(ps, its, at),
    B.told(tl, ps)), url, root) == True{} : Bool}

# LAW: a package put in front leaves the ones named after it
law named_after:
  for hit: Bool
  for +ps: List<&2, B.Pack>
  for +its: String
  for +at: String
  for +rest: List<&2, B.Beside>
  for +url: String
  for +root: String
  for ih: {Laws.named(rest, url, root) == True{} : Bool}
  {Laws.named(B.told.put(hit, _u => B.one(ps, its, at), rest), url, root) == True{} : Bool}

def named_after(hit, _ps, its, at, rest, url, root, ih):
  match hit:
    case True{}:
      or_right(Bool.and(String.eq(its, url), String.eq(at, root)), Laws.named(rest, url, root), ih)
    case False{}:
      ih

def named_here(later, its, at, ps, tl, url, root, e, ih, here, tell):
  match later:
    case True{}:
      named_after(Bool.and(Bool.not(B.there(tl, its, at)), B.is_told(ps, its, at)), ps, its, at, B.told(tl, ps), url,
        root, ih(e))
    case False{}:
      +same = Bool.and(String.eq(its, url), String.eq(at, root))
      +both : {same == True{} : Bool} = or_either(same, False{}, same, a => a, b => Eq.bit.absurd(&2, {same == True{}
        : Bool}, b), here)
      +eu = Str.string_eq_true(its, url, Eq.and.left(String.eq(its, url), String.eq(at, root), both))
      +er = Str.string_eq_true(at, root, Eq.and.right(String.eq(its, url), String.eq(at, root), both))
      %Equal.sym(String, its, url, eu)
        : {Laws.named(B.told.put(Bool.and(Bool.not(B.there(tl, _, at)), B.is_told(ps, _, at)), _u => B.one(ps, _, at),
          B.told(tl, ps)), url, root) == True{} : Bool}
      %Equal.sym(String, at, root, er)
        : {Laws.named(B.told.put(Bool.and(Bool.not(B.there(tl, url, _)), B.is_told(ps, url, _)),
          _u => B.one(ps, url, _), B.told(tl, ps)), url, root) == True{} : Bool}
      %Equal.sym(Bool, B.there(tl, url, root), False{}, e)
        : {Laws.named(B.told.put(Bool.and(Bool.not(_), B.is_told(ps, url, root)), _u => B.one(ps, url, root),
          B.told(tl, ps)), url, root) == True{} : Bool}
      %Equal.sym(Bool, B.is_told(ps, url, root), True{}, tell)
        : {Laws.named(B.told.put(_, _u => B.one(ps, url, root), B.told(tl, ps)), url, root) == True{} : Bool}
      or_left(Bool.and(String.eq(url, url), String.eq(root, root)), Laws.named(B.told(tl, ps), url, root),
        Str.and_true(String.eq(url, url), String.eq(root, root), Eq.string_eq_self(url), Eq.string_eq_self(root)))

def named_there(qs, ps, url, root, is_there, tell):
  match qs:
    case []:
      Eq.bit.absurd(&2, {Laws.named(B.told([], ps), url, root) == True{} : Bool}, is_there)
    case B.Pack{_name, _hash, +its, _rev, _tag, +at} <> +tl:
      named_here(B.there(tl, url, root), its, at, ps, tl, url, root, {==}, ih => named_there(tl, ps, url, root, ih,
        tell), is_there, tell)

# LAW: one of two is one that came along
law one_came:
  for hit: Bool
  for +xs: List<&2, B.Pack>
  for +name: String
  for +hash: String
  for +rev: String
  for +tag: String
  for +ys: List<&2, B.Pack>
  for +other: String
  for +ohash: String
  for +orev: String
  for +otag: String
  for +zs: List<&2, B.Pack>
  for +url: String
  for +root: String
  for +e: {String.eq(name, hash) == hit : Bool}
  for +came: {Bool.or(hit, String.eq(other, ohash)) == True{} : Bool}
  {B.came(List.append(&2, B.Pack, xs, B.Pack{name, hash, url, rev, tag, root}
    <> List.append(&2, B.Pack, ys, B.Pack{other, ohash, url, orev, otag, root} <> zs)), url, root) == True{} : Bool}

# LAW: what came along later in a list came along in it
law came_later:
  for xs: List<&2, B.Pack>
  for +pack: B.Pack
  for +rest: List<&2, B.Pack>
  for +url: String
  for +root: String
  for +e: {B.came(rest, url, root) == True{} : Bool}
  {B.came(List.append(&2, B.Pack, xs, pack <> rest), url, root) == True{} : Bool}

def came_later(xs, pack, rest, url, root, e):
  match xs:
    case []:
      or_right(Bool.and(B.is_of(pack, url, root), Bool.not(B.is_own(pack))), B.came(rest, url, root), e)
    case +hd <> +tl:
      or_right(Bool.and(B.is_of(hd, url, root), Bool.not(B.is_own(hd))),
        B.came(List.append(&2, B.Pack, tl, pack <> rest), url, root), came_later(tl, pack, rest, url, root, e))

def one_came(hit, xs, name, hash, rev, tag, ys, other, ohash, orev, otag, zs, url, root, e, came):
  match hit:
    case True{}:
      came_found(xs, name, hash, rev, tag, List.append(&2, B.Pack, ys, B.Pack{other, ohash, url, orev, otag, root}
        <> zs), url, root, e)
    case False{}:
      came_later(xs, B.Pack{name, hash, url, rev, tag, root}, List.append(&2, B.Pack, ys, B.Pack{other, ohash, url,
        orev, otag, root} <> zs), url, root, came_found(ys, other, ohash, orev, otag, zs, url, root, came))

def Laws.two_commits_named(
  xs,
  name,
  hash,
  rev,
  tag,
  ys,
  other,
  ohash,
  orev,
  otag,
  zs,
  url,
  root,
  files,
  commits,
  came,
  ps,
  are
):
  %are : {Laws.named(B.told(_, _), url, root) == True{} : Bool}
  +all = List.append(&2, B.Pack, xs, B.Pack{name, hash, url, rev, tag, root}
    <> List.append(&2, B.Pack, ys, B.Pack{other, ohash, url, orev, otag, root} <> zs))
  named_there(all, all, url, root,
    there_found(xs, name, hash, rev, tag, List.append(&2, B.Pack, ys, B.Pack{other, ohash, url, orev, otag, root}
      <> zs), url, root),
    Str.and_true(B.differ(all, url, root), B.came(all, url, root),
      differ_found(xs, name, hash, rev, tag, ys, other, ohash, orev, otag, zs, url, root, files, commits),
      one_came(String.eq(name, hash), xs, name, hash, rev, tag, ys, other, ohash, orev, otag, zs, url, root, {==},
        came)))

# LAW: one that is not to be told is not named
law untold:
  for qs: List<&2, B.Pack>
  for +ps: List<&2, B.Pack>
  for +url: String
  for +root: String
  for +not_told: {B.is_told(ps, url, root) == False{} : Bool}
  {Laws.named(B.told(qs, ps), url, root) == False{} : Bool}

# LAW: whichever package is put in front of the rest
law untold_put:
  for same: Bool
  for +its: String
  for +at: String
  for +last: Bool
  for +ps: List<&2, B.Pack>
  for +rest: List<&2, B.Beside>
  for +url: String
  for +root: String
  for +e: {Bool.and(String.eq(its, url), String.eq(at, root)) == same : Bool}
  for +not_told: {B.is_told(ps, url, root) == False{} : Bool}
  for +ih: {Laws.named(rest, url, root) == False{} : Bool}
  {Laws.named(B.told.put(Bool.and(last, B.is_told(ps, its, at)), _u => B.one(ps, its, at), rest), url, root) == False{}
    : Bool}

# LAW: another package put there is not this one
law other_put:
  for hit: Bool
  for +its: String
  for +at: String
  for +ps: List<&2, B.Pack>
  for +rest: List<&2, B.Beside>
  for +url: String
  for +root: String
  for +e: {Bool.and(String.eq(its, url), String.eq(at, root)) == False{} : Bool}
  for +ih: {Laws.named(rest, url, root) == False{} : Bool}
  {Laws.named(B.told.put(hit, _u => B.one(ps, its, at), rest), url, root) == False{} : Bool}

def other_put(hit, its, at, _ps, rest, url, root, e, ih):
  match hit:
    case True{}:
      %Equal.sym(Bool, Bool.and(String.eq(its, url), String.eq(at, root)), False{}, e)
        : {Bool.or(_, Laws.named(rest, url, root)) == False{} : Bool}
      ih
    case False{}:
      ih

# LAW: an `and` whose right side does not hold does not
law and_false:
  for left: Bool
  {Bool.and(left, False{}) == False{} : Bool}

def and_false(left):
  match left:
    case True{}:
      {==}
    case False{}:
      {==}

def untold_put(same, its, at, last, ps, rest, url, root, e, not_told, ih):
  match same:
    case True{}:
      +eu = Str.string_eq_true(its, url, Eq.and.left(String.eq(its, url), String.eq(at, root), e))
      +er = Str.string_eq_true(at, root, Eq.and.right(String.eq(its, url), String.eq(at, root), e))
      %Equal.sym(String, its, url, eu)
        : {Laws.named(B.told.put(Bool.and(last, B.is_told(ps, _, at)), _u => B.one(ps, _, at), rest), url, root)
          == False{} : Bool}
      %Equal.sym(String, at, root, er)
        : {Laws.named(B.told.put(Bool.and(last, B.is_told(ps, url, _)), _u => B.one(ps, url, _), rest), url, root)
          == False{} : Bool}
      %Equal.sym(Bool, B.is_told(ps, url, root), False{}, not_told)
        : {Laws.named(B.told.put(Bool.and(last, _), _u => B.one(ps, url, root), rest), url, root) == False{} : Bool}
      %Equal.sym(Bool, Bool.and(last, False{}), False{}, and_false(last))
        : {Laws.named(B.told.put(_, _u => B.one(ps, url, root), rest), url, root) == False{} : Bool}
      ih
    case False{}:
      other_put(Bool.and(last, B.is_told(ps, its, at)), its, at, ps, rest, url, root, e, ih)

def untold(qs, ps, url, root, not_told):
  match qs:
    case []:
      {==}
    case B.Pack{_name, _hash, +its, _rev, _tag, +at} <> +tl:
      untold_put(Bool.and(String.eq(its, url), String.eq(at, root)), its, at, Bool.not(B.there(tl, its, at)), ps,
        B.told(tl, ps), url, root, {==}, not_told, untold(tl, ps, url, root, not_told))

# LAW: a package with one hash has no other version
law no_other:
  for ps: List<&2, B.Pack>
  for +url: String
  for +root: String
  for +hash: String
  for +rev: String
  for +same: {Laws.one.hash(ps, url, root, hash) == True{} : Bool}
  {B.other(ps, url, root, hash, rev) == False{} : Bool}

# LAW: neither side of an `or` that holds nowhere
law or_none:
  for left: Bool
  for right: Bool
  for one: {left == False{} : Bool}
  for two: {right == False{} : Bool}
  {Bool.or(left, right) == False{} : Bool}

def or_none(left, _right, one, two):
  match left:
    case True{}:
      one
    case False{}:
      two

# LAW: one of the package, with its hash, is no other version of it
law same_no_other:
  for of: Bool
  for same: Bool
  for +far: Bool
  for e: {Bool.or(Bool.not(of), same) == True{} : Bool}
  {Bool.and(of, Bool.and(Bool.not(same), far)) == False{} : Bool}

def same_no_other(of, same, far, e):
  match of:
    case True{}:
      match same:
        case True{}:
          {==}
        case False{}:
          Eq.bit.absurd(&2, {Bool.and(True{}, Bool.and(True{}, far)) == False{} : Bool}, e)
    case False{}:
      {==}

def no_other(ps, url, root, hash, rev, same):
  match ps:
    case []:
      {==}
    case B.Pack{+name, +its, +from, +at_rev, +tag, +at} <> +tl:
      +of = Bool.and(String.eq(from, url), String.eq(at, root))
      +one = Bool.or(Bool.not(of), String.eq(its, hash))
      or_none(Bool.and(of, Bool.and(Bool.not(String.eq(its, hash)), Bool.not(String.eq(at_rev, rev)))),
        B.other(tl, url, root, hash, rev),
        same_no_other(of, String.eq(its, hash), Bool.not(String.eq(at_rev, rev)),
          Eq.and.left(one, Laws.one.hash(tl, url, root, hash), same)),
        no_other(tl, url, root, hash, rev, Eq.and.right(one, Laws.one.hash(tl, url, root, hash), same)))

# LAW: so no two of it differ
law no_differ:
  for ps: List<&2, B.Pack>
  for +url: String
  for +root: String
  for +hash: String
  for +same: {Laws.one.hash(ps, url, root, hash) == True{} : Bool}
  {B.differ(ps, url, root) == False{} : Bool}

# LAW: whether or not the first of them is the package
law no_differ_step:
  for of: Bool
  for +its: String
  for +rev: String
  for +tl: List<&2, B.Pack>
  for +url: String
  for +root: String
  for +hash: String
  for e: {Bool.or(Bool.not(of), String.eq(its, hash)) == True{} : Bool}
  for +rest: {Laws.one.hash(tl, url, root, hash) == True{} : Bool}
  {Bool.and(of, B.other(tl, url, root, its, rev)) == False{} : Bool}

def no_differ_step(of, its, rev, tl, url, root, hash, e, rest):
  match of:
    case True{}:
      %Equal.sym(String, its, hash, Str.string_eq_true(its, hash, e))
        : {B.other(tl, url, root, _, rev) == False{} : Bool}
      no_other(tl, url, root, hash, rev, rest)
    case False{}:
      {==}

def no_differ(ps, url, root, hash, same):
  match ps:
    case []:
      {==}
    case B.Pack{+name, +its, +from, +rev, +tag, +at} <> +tl:
      +of = Bool.and(String.eq(from, url), String.eq(at, root))
      +one = Bool.or(Bool.not(of), String.eq(its, hash))
      +rest = Eq.and.right(one, Laws.one.hash(tl, url, root, hash), same)
      or_none(Bool.and(of, B.other(tl, url, root, its, rev)), B.differ(tl, url, root),
        no_differ_step(of, its, rev, tl, url, root, hash, Eq.and.left(one, Laws.one.hash(tl, url, root, hash), same),
          rest),
        no_differ(tl, url, root, hash, rest))

def Laws.same_files_not_named(ps, url, root, hash, same):
  untold(ps, ps, url, root,
    (%Equal.sym(Bool, B.differ(ps, url, root), False{}, no_differ(ps, url, root, hash, same))
      : {Bool.and(_, B.came(ps, url, root)) == False{} : Bool}
    {==}))

# LAW: a package ez.toml names wherever it is did not come along
law none_came:
  for ps: List<&2, B.Pack>
  for +url: String
  for +root: String
  for +own: {Laws.all.own(ps, url, root) == True{} : Bool}
  {B.came(ps, url, root) == False{} : Bool}

# LAW: neither does the first of them
law own_not_came:
  for of: Bool
  for own: Bool
  for e: {Bool.or(Bool.not(of), own) == True{} : Bool}
  {Bool.and(of, Bool.not(own)) == False{} : Bool}

def own_not_came(of, own, e):
  match of:
    case True{}:
      match own:
        case True{}:
          {==}
        case False{}:
          Eq.bit.absurd(&2, {Bool.and(True{}, Bool.not(False{})) == False{} : Bool}, e)
    case False{}:
      {==}

def none_came(ps, url, root, own):
  match ps:
    case []:
      {==}
    case B.Pack{+name, +hash, +from, +rev, +tag, +at} <> +tl:
      +of = Bool.and(String.eq(from, url), String.eq(at, root))
      +mine = Bool.not(String.eq(name, hash))
      +one = Bool.or(Bool.not(of), mine)
      or_none(Bool.and(of, Bool.not(mine)), B.came(tl, url, root),
        own_not_came(of, mine, Eq.and.left(one, Laws.all.own(tl, url, root), own)),
        none_came(tl, url, root, Eq.and.right(one, Laws.all.own(tl, url, root), own)))

def Laws.own_choice_not_named(ps, url, root, own):
  untold(ps, ps, url, root,
    (%Equal.sym(Bool, B.came(ps, url, root), False{}, none_came(ps, url, root, own))
      : {Bool.and(B.differ(ps, url, root), _) == False{} : Bool}
    and_false(B.differ(ps, url, root))))

# ---------------------------------------------------------------------------
# what is said of one

# LAW: a version put in front, unless it is shown, is shown
law version_put:
  for of: Bool
  for seen: Bool
  for +its: String
  for +rev: String
  for +to: String
  for +by: List<&2, String>
  for +rest: List<&2, B.At>
  for +hash: String
  for +e: {B.shows(rest, its) == seen : Bool}
  {B.shows(B.ats.put(Bool.and(of, Bool.not(seen)), B.At{its, rev, to, by}, rest), hash)
    == Bool.or(Bool.and(of, String.eq(its, hash)), B.shows(rest, hash)) : Bool}

# LAW: one that is shown already adds nothing
law shown_already:
  for hit: Bool
  for +its: String
  for +rest: List<&2, B.At>
  for +hash: String
  for +e: {B.shows(rest, its) == True{} : Bool}
  for +same: {String.eq(its, hash) == hit : Bool}
  {B.shows(rest, hash) == Bool.or(hit, B.shows(rest, hash)) : Bool}

def shown_already(hit, its, rest, hash, e, same):
  match hit:
    case True{}:
      %Str.string_eq_true(its, hash, same) : {B.shows(rest, _) == True{} : Bool}
      e
    case False{}:
      {==}

def version_put(of, seen, its, _rev, _to, _by, rest, hash, e):
  match of:
    case True{}:
      match seen:
        case True{}:
          shown_already(String.eq(its, hash), its, rest, hash, e, {==})
        case False{}:
          {==}
    case False{}:
      {==}

def Laws.versions_are_all(qs, ps, url, root, hash):
  match qs:
    case []:
      {==}
    case B.Pack{+name, +its, +from, +rev, +tag, +at} <> +tl:
      +of = Bool.and(String.eq(from, url), String.eq(at, root))
      +rest = B.versions(tl, ps, url, root)
      +one = Bool.and(of, String.eq(its, hash))
      Equal.trans(Bool, B.shows(B.versions(B.Pack{name, its, from, rev, tag, at} <> tl, ps, url, root), hash),
        Bool.or(one, B.shows(rest, hash)), Bool.or(one, Laws.has(tl, url, root, hash)),
        version_put(of, B.shows(rest, its), its, rev, B.ref(tag, rev), B.names.at(ps, url, rev), rest, hash, {==}),
        Equal.cong(Bool, Bool, b => Bool.or(one, b), B.shows(rest, hash), Laws.has(tl, url, root, hash),
          Laws.versions_are_all(tl, ps, url, root, hash)))

# LAW: a name put in front leaves those there are
law name_kept:
  for hit: Bool
  for +one: String
  for +rest: List<&2, String>
  for +name: String
  for +e: {L.seen.holds(rest, name) == True{} : Bool}
  {L.seen.holds(B.names.put(hit, one, rest), name) == True{} : Bool}

# LAW: whether it is that name or another
law name_kept.step:
  for hit: Bool
  for +rest: List<&2, String>
  for +name: String
  for e: {L.seen.holds(rest, name) == True{} : Bool}
  {L.any.step(hit, _u => L.seen.holds(rest, name)) == True{} : Bool}

def name_kept.step(hit, _rest, _name, e):
  match hit:
    case True{}:
      {==}
    case False{}:
      e

def name_kept(hit, one, rest, name, e):
  match hit:
    case True{}:
      name_kept.step(String.eq(one, name), rest, name, e)
    case False{}:
      e

# LAW: a name put in front is there
law name_there:
  for +name: String
  for +rest: List<&2, String>
  {L.seen.holds(name <> rest, name) == True{} : Bool}

def name_there(name, rest):
  %Equal.sym(Bool, String.eq(name, name), True{}, Eq.string_eq_self(name))
    : {L.any.step(_, _u => L.seen.holds(rest, name)) == True{} : Bool}
  {==}

def Laws.at_its_commit_with_it(xs, name, hash, url, rev, tag, root, ys, own):
  match xs:
    case []:
      +rest = B.names.at(ys, url, rev)
      %Equal.sym(Bool, String.eq(name, hash), False{}, own)
        : {L.seen.holds(B.names.put(Bool.and(Bool.not(_), Bool.and(String.eq(url, url), String.eq(rev, rev))), name,
          rest), name) == True{} : Bool}
      %Equal.sym(Bool, String.eq(url, url), True{}, Eq.string_eq_self(url))
        : {L.seen.holds(B.names.put(Bool.and(_, String.eq(rev, rev)), name, rest), name) == True{} : Bool}
      %Equal.sym(Bool, String.eq(rev, rev), True{}, Eq.string_eq_self(rev))
        : {L.seen.holds(B.names.put(_, name, rest), name) == True{} : Bool}
      name_there(name, rest)
    case B.Pack{+hname, +hhash, +its, +at, _tag, _root} <> +tl:
      name_kept(Bool.and(Bool.not(String.eq(hname, hhash)), Bool.and(String.eq(its, url), String.eq(at, rev))), hname,
        B.names.at(List.append(&2, B.Pack, tl, B.Pack{name, hash, url, rev, tag, root} <> ys), url, rev), name,
        Laws.at_its_commit_with_it(tl, name, hash, url, rev, tag, root, ys, own))

def Laws.at_another_moved(xs, name, hash, url, orev, tag, root, ys, rev, own, away):
  match xs:
    case []:
      +rest = B.names.off(ys, url, rev)
      %Equal.sym(Bool, String.eq(name, hash), False{}, own)
        : {L.seen.holds(B.names.put(Bool.and(Bool.not(_), Bool.and(String.eq(url, url), Bool.not(String.eq(orev,
          rev)))), name, rest), name) == True{} : Bool}
      %Equal.sym(Bool, String.eq(url, url), True{}, Eq.string_eq_self(url))
        : {L.seen.holds(B.names.put(Bool.and(_, Bool.not(String.eq(orev, rev))), name, rest), name) == True{} : Bool}
      %Equal.sym(Bool, String.eq(orev, rev), False{}, away)
        : {L.seen.holds(B.names.put(Bool.not(_), name, rest), name) == True{} : Bool}
      name_there(name, rest)
    case B.Pack{+hname, +hhash, +its, +at, _tag, _root} <> +tl:
      name_kept(Bool.and(Bool.not(String.eq(hname, hhash)), Bool.and(String.eq(its, url), Bool.not(String.eq(at,
        rev)))), hname, B.names.off(List.append(&2, B.Pack, tl, B.Pack{name, hash, url, orev, tag, root} <> ys), url,
        rev), name, Laws.at_another_moved(tl, name, hash, url, orev, tag, root, ys, rev, own, away))

# LAW: a dependency is left out when any reason to is there
law left_out:
  for along: Bool
  for its: Bool
  for at: Bool
  for +name: String
  for +rest: List<&2, String>
  for e: {Bool.or(along, Bool.or(Bool.not(its), at)) == True{} : Bool}
  {B.names.put(Bool.and(Bool.not(along), Bool.and(its, Bool.not(at))), name, rest) == rest : List<&2, String>}

def left_out(along, its, at, name, rest, e):
  match along:
    case True{}:
      {==}
    case False{}:
      match its:
        case True{}:
          match at:
            case True{}:
              {==}
            case False{}:
              Eq.bit.absurd(&2, {name <> rest == rest : List<&2, String>}, e)
        case False{}:
          {==}

def Laws.others_stay(name, hash, its, at, _tag, _root, tl, url, rev, stays):
  left_out(String.eq(name, hash), String.eq(its, url), String.eq(at, rev), name, B.names.off(tl, url, rev), stays)

# LAW: ways put in front of others are in front of the ones after them too
law way_before:
  for names: List<&2, String>
  for +url: String
  for +to: String
  for +left: List<&2, B.Way>
  for +tl: List<&2, B.Way>
  for +more: List<&2, B.Way>
  for ih: {left == List.append(&2, B.Way, tl, more) : List<&2, B.Way>}
  {B.ways.put(names, url, to, left) == List.append(&2, B.Way, B.ways.put(names, url, to, tl), more) : List<&2, B.Way>}

def way_before(names, url, to, left, tl, more, ih):
  match names:
    case []:
      ih
    case +hd <> +rest:
      Equal.cong(List<&2, B.Way>, List<&2, B.Way>, l => B.Way{url, to, hd <> rest} <> l, left,
        List.append(&2, B.Way, tl, more), ih)

def Laws.each_version_has_a_way(xs, hash, rev, ref, by, ys, ps, url, hd, tl, off):
  match xs:
    case []:
      %Equal.sym(List<&2, String>, B.names.off(ps, url, rev), hd <> tl, off)
        : {B.ways.put(_, url, ref, B.ways(ys, ps, url)) == B.Way{url, ref, hd <> tl} <> B.ways(ys, ps, url)
          : List<&2, B.Way>}
      {==}
    case B.At{_hhash, +hrev, +href, _hby} <> +more:
      way_before(B.names.off(ps, url, hrev), url, href,
        B.ways(List.append(&2, B.At, more, B.At{hash, rev, ref, by} <> ys), ps, url), B.ways(more, ps, url),
        B.Way{url, ref, hd <> tl} <> B.ways(ys, ps, url),
        Laws.each_version_has_a_way(more, hash, rev, ref, by, ys, ps, url, hd, tl, off))

# LAW: a package ez.toml names is one of those it names
law owned_through:
  for xs: List<&2, B.Pack>
  for +name: String
  for +hash: String
  for +url: String
  for +rev: String
  for +tag: String
  for +at: String
  for +ys: List<&2, B.Pack>
  for +own: {String.eq(name, hash) == False{} : Bool}
  {B.owned(List.append(&2, B.Pack, xs, B.Pack{name, hash, url, rev, tag, at} <> ys))
    == List.append(&2, B.Pack, B.owned(xs), B.Pack{name, hash, url, rev, tag, at} <> B.owned(ys)) : List<&2, B.Pack>}

# LAW: whichever is in front of it
law owned_before:
  for hit: Bool
  for +one: B.Pack
  for +left: List<&2, B.Pack>
  for +tl: List<&2, B.Pack>
  for +more: List<&2, B.Pack>
  for ih: {left == List.append(&2, B.Pack, tl, more) : List<&2, B.Pack>}
  {B.owned.put(hit, one, left) == List.append(&2, B.Pack, B.owned.put(hit, one, tl), more) : List<&2, B.Pack>}

def owned_before(hit, one, left, tl, more, ih):
  match hit:
    case True{}:
      Equal.cong(List<&2, B.Pack>, List<&2, B.Pack>, l => one <> l, left, List.append(&2, B.Pack, tl, more), ih)
    case False{}:
      ih

def owned_through(xs, name, hash, url, rev, tag, at, ys, own):
  match xs:
    case []:
      +pack : B.Pack = B.Pack{name, hash, url, rev, tag, at}
      %Equal.sym(Bool, String.eq(name, hash), False{}, own)
        : {B.owned.put(Bool.not(_), pack, B.owned(ys)) == pack <> B.owned(ys) : List<&2, B.Pack>}
      {==}
    case +hd <> +tl:
      owned_before(B.is_own(hd), hd,
        B.owned(List.append(&2, B.Pack, tl, B.Pack{name, hash, url, rev, tag, at} <> ys)), B.owned(tl),
        B.Pack{name, hash, url, rev, tag, at} <> B.owned(ys),
        owned_through(tl, name, hash, url, rev, tag, at, ys, own))

# LAW: a repository with two that differ is kept
law kept_found:
  for xs: List<&2, B.Pack>
  for +name: String
  for +hash: String
  for +rev: String
  for +tag: String
  for +rest: List<&2, B.Pack>
  for +os: List<&2, B.Pack>
  for +url: String
  for +at: String
  for +two: {B.differ(os, url, at) == True{} : Bool}
  {B.kept(List.append(&2, B.Pack, xs, B.Pack{name, hash, url, rev, tag, at} <> rest), os, url) == True{} : Bool}

def kept_found(xs, name, hash, rev, tag, rest, os, url, at, two):
  match xs:
    case []:
      or_left(Bool.and(String.eq(url, url), B.differ(os, url, at)), B.kept(rest, os, url),
        Str.and_true(String.eq(url, url), B.differ(os, url, at), Eq.string_eq_self(url), two))
    case B.Pack{_name, _hash, +its, _rev, _tag, +hat} <> +tl:
      or_right(Bool.and(String.eq(its, url), B.differ(os, url, hat)),
        B.kept(List.append(&2, B.Pack, tl, B.Pack{name, hash, url, rev, tag, at} <> rest), os, url),
        kept_found(tl, name, hash, rev, tag, rest, os, url, at, two))

def Laws.kept_has_no_way(
  xs,
  name,
  hash,
  rev,
  tag,
  ys,
  other,
  ohash,
  orev,
  otag,
  zs,
  url,
  at,
  root,
  files,
  commits,
  own,
  oown
):
  +one : B.Pack = B.Pack{name, hash, url, rev, tag, at}
  +two : B.Pack = B.Pack{other, ohash, url, orev, otag, at}
  +rest = List.append(&2, B.Pack, ys, two <> zs)
  +ps = List.append(&2, B.Pack, xs, one <> rest)
  +left = List.append(&2, B.Pack, B.owned(ys), two <> B.owned(zs))
  +os = List.append(&2, B.Pack, B.owned(xs), one <> left)
  +is_os : {B.owned(ps) == os : List<&2, B.Pack>} = Equal.trans(List<&2, B.Pack>, B.owned(ps),
    List.append(&2, B.Pack, B.owned(xs), one <> B.owned(rest)), os,
    owned_through(xs, name, hash, url, rev, tag, at, rest, own),
    Equal.cong(List<&2, B.Pack>, List<&2, B.Pack>, l => List.append(&2, B.Pack, B.owned(xs), one <> l), B.owned(rest),
      left, owned_through(ys, other, ohash, url, orev, otag, at, zs, oown)))
  +vs = B.versions(ps, ps, url, root)
  %Equal.sym(List<&2, B.Pack>, B.owned(ps), os, is_os)
    : {B.ways.unkept(B.kept(_, _, url), B.ways(vs, ps, url)) == [] : List<&2, B.Way>}
  %Equal.sym(Bool, B.kept(os, os, url), True{}, kept_found(B.owned(xs), name, hash, rev, tag, left, os, url, at,
    differ_found(B.owned(xs), name, hash, rev, tag, B.owned(ys), other, ohash, orev, otag, B.owned(zs), url, at, files,
      commits)))
    : {B.ways.unkept(_, B.ways(vs, ps, url)) == [] : List<&2, B.Way>}
  {==}

# ---------------------------------------------------------------------------
# what the commands that write a lock say

def Laws.with_a_way_said(_url, _root, _ats, _hd, _tl, _bs):
  {==}

def Laws.without_one_left(_url, _root, _ats, _bs):
  {==}
