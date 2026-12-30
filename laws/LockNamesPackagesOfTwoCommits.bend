# When dependencies of ez.toml are at two commits of one repository, and a
# package of it that came along with them (laws/MembersComeAlong.bend) has
# other files in each, ez names that package, every version of it, the
# dependencies at each version's commit, and for each version the command that
# puts every dependency of that repository at its commit. bend takes the two
# for different packages, so a value of a type from one is refused where the
# other's is expected.
#
# A package is named when two dependencies the lock was made from are of one
# directory of one repository, have different hashes and different commits, and
# one of the two came along. One that is the same in both commits is not named,
# since the lock has it once, nor is one ez.toml names itself at both: that is
# somebody's choice. When ez.toml names any package of the repository at two
# commits, no command is given, since they cannot both be put at one.
#
# `ez doctor` says it every time, and `ez lock`, `ez add` and `ez remove` when
# they write a lock that is not the one that was there and there is a command
# to give, each after the note of laws/LockNamesDoubledPackages.bend, whose
# laws say where. It is a note, and changes nothing a command writes nor how it
# ends. What the lines say is wording and no guarantee.
#
# also rests on: laws/MembersComeAlong.bend, laws/LockNamesDoubledPackages.bend
import Base
import ../src/ledger/manifest.bend as M
import ../src/lock/lock.bend as L
import ../src/versions/beside.bend as B

# ---------------------------------------------------------------------------
# law vocabulary: ez never calls these

# whether a package is one of those named
def named(bs: List<&2, B.Beside>, +url: String, +root: String) -> Bool:
  match bs:
    case []:
      False{}
    case B.Beside{its, at, _ats, _ways} <> tl:
      rest = named(tl, url, root)
      Bool.or(Bool.and(String.eq(its, url), String.eq(at, root)), rest)

# whether every one of these that is the package has this hash
def one.hash(ps: List<&2, B.Pack>, +url: String, +root: String, +hash: String) -> Bool:
  match ps:
    case []:
      True{}
    case B.Pack{_name, its, from, _rev, _tag, at} <> tl:
      rest = one.hash(tl, url, root, hash)
      Bool.and(Bool.or(Bool.not(Bool.and(String.eq(from, url), String.eq(at, root))), String.eq(its, hash)), rest)

# whether ez.toml names every one of these that is the package
def all.own(ps: List<&2, B.Pack>, +url: String, +root: String) -> Bool:
  match ps:
    case []:
      True{}
    case B.Pack{name, hash, from, _rev, _tag, at} <> tl:
      rest = all.own(tl, url, root)
      Bool.and(Bool.or(Bool.not(Bool.and(String.eq(from, url), String.eq(at, root))), Bool.not(String.eq(name, hash))),
        rest)

# whether one of these is the package with this hash
def has(ps: List<&2, B.Pack>, +url: String, +root: String, +hash: String) -> Bool:
  match ps:
    case []:
      False{}
    case B.Pack{_name, its, from, _rev, _tag, at} <> tl:
      rest = has(tl, url, root, hash)
      Bool.or(Bool.and(Bool.and(String.eq(from, url), String.eq(at, root)), String.eq(its, hash)), rest)

# the ways given for a package
def ways.of(beside: B.Beside) -> List<&2, B.Way>:
  B.Beside{_url, _root, _ats, ways} = beside
  ways

# ---------------------------------------------------------------------------
# what is read

# LAW: a dependency from git is a package of its repository
law git_dependency_read:
  for xs: List<&2, M.Dep>
  for +name: String
  for +hash: String
  for +entry: String
  for +url: String
  for +rev: String
  for +tag: String
  for +root: String
  for +nar: String
  for +vend: Bool
  for +ys: List<&2, M.Dep>
  {B.packs(List.append(&2, M.Dep, xs, M.Dep{name, hash, entry, M.Git{url, rev, tag, root, nar, vend}} <> ys))
    == List.append(&2, B.Pack, B.packs(xs), B.Pack{name, hash, url, rev, tag, root} <> B.packs(ys))
    : List<&2, B.Pack>}

# ---------------------------------------------------------------------------
# which packages are named

# LAW: one that is there from two commits, with other files in each, is, when
# one of the two came along
law two_commits_named:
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
  for +files: {String.eq(ohash, hash) == False{} : Bool}
  for +commits: {String.eq(orev, rev) == False{} : Bool}
  for +came: {Bool.or(String.eq(name, hash), String.eq(other, ohash)) == True{} : Bool}
  for +ps: List<&2, B.Pack>
  for +are: {List.append(&2, B.Pack, xs, B.Pack{name, hash, url, rev, tag, root}
    <> List.append(&2, B.Pack, ys, B.Pack{other, ohash, url, orev, otag, root} <> zs)) == ps : List<&2, B.Pack>}
  {named(B.told(ps, ps), url, root) == True{} : Bool}

# LAW: one with the same files wherever it is from is not
law same_files_not_named:
  for +ps: List<&2, B.Pack>
  for +url: String
  for +root: String
  for +hash: String
  for +same: {one.hash(ps, url, root, hash) == True{} : Bool}
  {named(B.told(ps, ps), url, root) == False{} : Bool}

# LAW: nor is one that ez.toml names wherever it is from
law own_choice_not_named:
  for +ps: List<&2, B.Pack>
  for +url: String
  for +root: String
  for +own: {all.own(ps, url, root) == True{} : Bool}
  {named(B.told(ps, ps), url, root) == False{} : Bool}

# ---------------------------------------------------------------------------
# what is said of one

# LAW: its versions are those there are, and no other
law versions_are_all:
  for qs: List<&2, B.Pack>
  for +ps: List<&2, B.Pack>
  for +url: String
  for +root: String
  for +hash: String
  {B.shows(B.versions(qs, ps, url, root), hash) == has(qs, url, root, hash) : Bool}

# LAW: a dependency of ez.toml at a version's commit is among those it is
# with
law at_its_commit_with_it:
  for xs: List<&2, B.Pack>
  for +name: String
  for +hash: String
  for +url: String
  for +rev: String
  for +tag: String
  for +root: String
  for +ys: List<&2, B.Pack>
  for +own: {String.eq(name, hash) == False{} : Bool}
  {L.seen.holds(B.names.at(List.append(&2, B.Pack, xs, B.Pack{name, hash, url, rev, tag, root} <> ys), url, rev), name)
    == True{} : Bool}

# LAW: a version whose commit some of them are not at has a way, which names
# those
law each_version_has_a_way:
  for xs: List<&2, B.At>
  for +hash: String
  for +rev: String
  for +ref: String
  for +by: List<&2, String>
  for +ys: List<&2, B.At>
  for +ps: List<&2, B.Pack>
  for +url: String
  for +hd: String
  for +tl: List<&2, String>
  for off: {B.names.off(ps, url, rev) == hd <> tl : List<&2, String>}
  {B.ways(List.append(&2, B.At, xs, B.At{hash, rev, ref, by} <> ys), ps, url)
    == List.append(&2, B.Way, B.ways(xs, ps, url), B.Way{url, ref, hd <> tl} <> B.ways(ys, ps, url))
    : List<&2, B.Way>}

# LAW: every dependency of ez.toml at another commit of the repository is one
# of those
law at_another_moved:
  for xs: List<&2, B.Pack>
  for +name: String
  for +hash: String
  for +url: String
  for +orev: String
  for +tag: String
  for +root: String
  for +ys: List<&2, B.Pack>
  for +rev: String
  for +own: {String.eq(name, hash) == False{} : Bool}
  for +away: {String.eq(orev, rev) == False{} : Bool}
  {L.seen.holds(B.names.off(List.append(&2, B.Pack, xs, B.Pack{name, hash, url, orev, tag, root} <> ys), url, rev),
    name) == True{} : Bool}

# LAW: and one that is at that commit, came along or is of another repository
# is not put in front of them
law others_stay:
  for +name: String
  for +hash: String
  for +its: String
  for +at: String
  for +tag: String
  for +root: String
  for +tl: List<&2, B.Pack>
  for +url: String
  for +rev: String
  for stays: {Bool.or(String.eq(name, hash), Bool.or(Bool.not(String.eq(its, url)), String.eq(at, rev))) == True{}
    : Bool}
  {B.names.off(B.Pack{name, hash, its, at, tag, root} <> tl, url, rev) == B.names.off(tl, url, rev)
    : List<&2, String>}

# LAW: a repository ez.toml names a package of at two commits has no way
law kept_has_no_way:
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
  for +at: String
  for +root: String
  for +files: {String.eq(ohash, hash) == False{} : Bool}
  for +commits: {String.eq(orev, rev) == False{} : Bool}
  for +own: {String.eq(name, hash) == False{} : Bool}
  for +oown: {String.eq(other, ohash) == False{} : Bool}
  {ways.of(B.one(List.append(&2, B.Pack, xs, B.Pack{name, hash, url, rev, tag, at}
    <> List.append(&2, B.Pack, ys, B.Pack{other, ohash, url, orev, otag, at} <> zs)), url, root)) == []
    : List<&2, B.Way>}

# ---------------------------------------------------------------------------
# what the commands that write a lock say

# LAW: a package with a way is said
law with_a_way_said:
  for +url: String
  for +root: String
  for +ats: List<&2, B.At>
  for +hd: B.Way
  for +tl: List<&2, B.Way>
  for +bs: List<&2, B.Beside>
  {B.movable(B.Beside{url, root, ats, hd <> tl} <> bs) == B.Beside{url, root, ats, hd <> tl} <> B.movable(bs)
    : List<&2, B.Beside>}

# LAW: and one with none is left to `ez doctor`
law without_one_left:
  for +url: String
  for +root: String
  for +ats: List<&2, B.At>
  for +bs: List<&2, B.Beside>
  {B.movable(B.Beside{url, root, ats, []} <> bs) == B.movable(bs) : List<&2, B.Beside>}
