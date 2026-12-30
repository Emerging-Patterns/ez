# versions/beside: the packages that came along with a git dependency
# (lock/along.bend) and are there from two commits of their repository, with
# other files in each (laws/LockNamesPackagesOfTwoCommits.bend). bend takes
# those for two packages, as it does two versions of one from the hub. The
# dependencies that brought them are settled by being at one commit, so the
# note gives the commands that put them there.
#
# A package of a repository is its directory, as in ez.toml
# (laws/AddTakesOnePackage.bend). Everything here is read from the ledger the
# lock was made from, which names what came along.
import Base
import ../ledger/manifest.bend as M

# a package of a repository a ledger names: the name and the hash it has
# there, and the commit and directory it is from
type Pack is Data:
  Pack{name: String, hash: String, url: String, rev: String, tag: String, root: String}

# one of the versions there are: its hash, its commit and what the commit is
# called, and the dependencies of ez.toml at that commit
type At is Data:
  At{hash: String, rev: String, ref: String, by: List<&2, String>}

# the command that puts dependencies at one commit
type Way is Data:
  Way{url: String, ref: String, names: List<&2, String>}

# a package that is there from two commits, and the ways to have one
type Beside is Data:
  Beside{url: String, root: String, ats: List<&2, At>, ways: List<&2, Way>}

# ---------------------------------------------------------------------------
# the packages of repositories

# a dependency from git ahead of the rest
def packs.put(src: M.Source, name: String, hash: String, rest: List<&2, Pack>) -> List<&2, Pack>:
  match src:
    case M.Git{url, rev, tag, root, _nar, _vend}:
      Pack{name, hash, url, rev, tag, root} <> rest
    case M.Hub{_named}:
      rest
    case M.Member{_path, _named}:
      rest

# every dependency from git
def packs(ds: List<&2, M.Dep>) -> List<&2, Pack>:
  match ds:
    case []:
      []
    case M.Dep{name, hash, _entry, src} <> tl:
      packs.put(src, name, hash, packs(tl))

# whether it is the package in this directory of this repository
def is_of(pack: Pack, +url: String, +root: String) -> Bool:
  Pack{_name, _hash, its, _rev, _tag, at} = pack
  Bool.and(String.eq(its, url), String.eq(at, root))

# whether ez.toml names it. One that came along goes by its hash.
def is_own(pack: Pack) -> Bool:
  Pack{name, hash, _url, _rev, _tag, _root} = pack
  Bool.not(String.eq(name, hash))

# whether it has other files than one with this hash, from another commit
def is_other(pack: Pack, +hash: String, +rev: String) -> Bool:
  Pack{_name, its, _url, at, _tag, _root} = pack
  Bool.and(Bool.not(String.eq(its, hash)), Bool.not(String.eq(at, rev)))

# ---------------------------------------------------------------------------
# which are there from two commits

# whether one of these is another version of the package
def other(ps: List<&2, Pack>, +url: String, +root: String, +hash: String, +rev: String) -> Bool:
  match ps:
    case []:
      False{}
    case +hd <> tl:
      rest = other(tl, url, root, hash, rev)
      Bool.or(Bool.and(is_of(hd, url, root), is_other(hd, hash, rev)), rest)

# whether two of these are
def differ(ps: List<&2, Pack>, +url: String, +root: String) -> Bool:
  match ps:
    case []:
      False{}
    case Pack{name, +hash, its, +rev, tag, at} <> +tl:
      rest = differ(tl, url, root)
      Bool.or(Bool.and(is_of(Pack{name, hash, its, rev, tag, at}, url, root), other(tl, url, root, hash, rev)), rest)

# whether one of these is the package and came along
def came(ps: List<&2, Pack>, +url: String, +root: String) -> Bool:
  match ps:
    case []:
      False{}
    case +hd <> tl:
      rest = came(tl, url, root)
      Bool.or(Bool.and(is_of(hd, url, root), Bool.not(is_own(hd))), rest)

# whether one of these is the package
def there(ps: List<&2, Pack>, +url: String, +root: String) -> Bool:
  match ps:
    case []:
      False{}
    case hd <> tl:
      rest = there(tl, url, root)
      Bool.or(is_of(hd, url, root), rest)

# whether the note is about the package
def is_told(+ps: List<&2, Pack>, +url: String, +root: String) -> Bool:
  Bool.and(differ(ps, url, root), came(ps, url, root))

# ---------------------------------------------------------------------------
# its versions, and how to have one

# a name ahead of the rest when it is taken
def names.put(hit: Bool, name: String, rest: List<&2, String>) -> List<&2, String>:
  match hit:
    case True{}:
      name <> rest
    case False{}:
      rest

# the dependencies of ez.toml from this repository, at this commit
def names.at(ps: List<&2, Pack>, +url: String, +rev: String) -> List<&2, String>:
  match ps:
    case []:
      []
    case Pack{+name, hash, its, at, _tag, _root} <> tl:
      names.put(Bool.and(Bool.not(String.eq(name, hash)), Bool.and(String.eq(its, url), String.eq(at, rev))), name,
        names.at(tl, url, rev))

# and those that are not
def names.off(ps: List<&2, Pack>, +url: String, +rev: String) -> List<&2, String>:
  match ps:
    case []:
      []
    case Pack{+name, hash, its, at, _tag, _root} <> tl:
      names.put(Bool.and(Bool.not(String.eq(name, hash)), Bool.and(String.eq(its, url), Bool.not(String.eq(at, rev)))),
        name, names.off(tl, url, rev))

# whether a version is among these
def shows(ats: List<&2, At>, +hash: String) -> Bool:
  match ats:
    case []:
      False{}
    case At{its, _rev, _ref, _by} <> tl:
      rest = shows(tl, hash)
      Bool.or(String.eq(its, hash), rest)

# what a commit is called: its tag, when the ledger has one
def ref(+tag: String, rev: String) -> String:
  Bool.pick(String, String.is_empty(tag), rev, tag)

# a version ahead of the rest when it is not there yet
def ats.put(hit: Bool, one: At, rest: List<&2, At>) -> List<&2, At>:
  match hit:
    case True{}:
      one <> rest
    case False{}:
      rest

# the versions there are of a package
def versions(qs: List<&2, Pack>, +ps: List<&2, Pack>, +url: String, +root: String) -> List<&2, At>:
  match qs:
    case []:
      []
    case Pack{name, +hash, its, +rev, +tag, at} <> tl:
      +rest = versions(tl, ps, url, root)
      ats.put(Bool.and(is_of(Pack{name, hash, its, rev, tag, at}, url, root), Bool.not(shows(rest, hash))),
        At{hash, rev, ref(tag, rev), names.at(ps, url, rev)}, rest)

# a way ahead of the rest, when it puts anything there
def ways.put(names: List<&2, String>, url: String, to: String, rest: List<&2, Way>) -> List<&2, Way>:
  match names:
    case []:
      rest
    case hd <> tl:
      Way{url, to, hd <> tl} <> rest

# for each version, what puts every dependency of the repository there
def ways(ats: List<&2, At>, +ps: List<&2, Pack>, +url: String) -> List<&2, Way>:
  match ats:
    case []:
      []
    case At{_hash, +rev, to, _by} <> tl:
      ways.put(names.off(ps, url, rev), url, to, ways(tl, ps, url))

# a package ahead of the rest when ez.toml names it
def owned.put(own: Bool, pack: Pack, rest: List<&2, Pack>) -> List<&2, Pack>:
  match own:
    case True{}:
      pack <> rest
    case False{}:
      rest

# the ones ez.toml names
def owned(ps: List<&2, Pack>) -> List<&2, Pack>:
  match ps:
    case []:
      []
    case +hd <> tl:
      owned.put(is_own(hd), hd, owned(tl))

# whether ez.toml names a package of the repository from two commits. That is
# somebody's choice, and they cannot both be put at one.
def kept(qs: List<&2, Pack>, +os: List<&2, Pack>, +url: String) -> Bool:
  match qs:
    case []:
      False{}
    case Pack{_name, _hash, its, _rev, _tag, +at} <> tl:
      rest = kept(tl, os, url)
      Bool.or(Bool.and(String.eq(its, url), differ(os, url, at)), rest)

# no way for a repository kept at two commits
def ways.unkept(kept: Bool, ways: List<&2, Way>) -> List<&2, Way>:
  match kept:
    case True{}:
      []
    case False{}:
      ways

# one package, its versions and the ways to have one
def one(+ps: List<&2, Pack>, +url: String, +root: String) -> Beside:
  +vs = versions(ps, ps, url, root)
  +os = owned(ps)
  Beside{url, root, vs, ways.unkept(kept(os, os, url), ways(vs, ps, url))}

# ---------------------------------------------------------------------------
# all of them

# a package ahead of the rest when it is told
def told.put(hit: Bool, one: Unit -> Beside, rest: List<&2, Beside>) -> List<&2, Beside>:
  match hit:
    case True{}:
      one(Unit{}) <> rest
    case False{}:
      rest

# each of these packages that is there from two commits, once
def told(qs: List<&2, Pack>, +ps: List<&2, Pack>) -> List<&2, Beside>:
  match qs:
    case []:
      []
    case Pack{_name, _hash, +url, _rev, _tag, +root} <> +tl:
      told.put(Bool.and(Bool.not(there(tl, url, root)), is_told(ps, url, root)), _u => one(ps, url, root), told(tl, ps))

# and of a ledger's dependencies
def all(ds: List<&2, M.Dep>) -> List<&2, Beside>:
  +ps = packs(ds)
  told(ps, ps)

# the ones there is a way for
def movable(bs: List<&2, Beside>) -> List<&2, Beside>:
  match bs:
    case []:
      []
    case Beside{url, root, ats, ways} <> tl:
      match ways:
        case []:
          movable(tl)
        case hd <> more:
          Beside{url, root, ats, hd <> more} <> movable(tl)

# ---------------------------------------------------------------------------
# the note

# a package as the note calls it
def label(url: String, +root: String) -> String:
  Bool.pick(String, String.eq(root, "."), "", root ++ " of ") ++ url

# what each version is, and which dependencies are at its commit
def at.lines(ats: List<&2, At>) -> List<&2, String>:
  match ats:
    case []:
      []
    case At{_hash, _rev, to, by} <> tl:
      ("  at " ++ to ++ ", with " ++ String.join(by, ", ")) <> at.lines(tl)

# the packages a command names
def flags(names: List<&2, String>) -> String:
  match names:
    case []:
      ""
    case hd <> tl:
      " --package " ++ hd ++ flags(tl)

# each way as a command
def way.words(ways: List<&2, Way>) -> List<&2, String>:
  match ways:
    case []:
      []
    case Way{url, to, names} <> tl:
      ("`ez add " ++ url ++ " " ++ to ++ flags(names) ++ "`") <> way.words(tl)

# the line that says how to have one version, when there is a way
def ways.line(ways: List<&2, Way>) -> List<&2, String>:
  match ways:
    case []:
      []
    case hd <> tl:
      ["  to have one: " ++ String.join(way.words(hd <> tl), ", or ")]

# what is said of one package
def one.lines(beside: Beside) -> List<&2, String>:
  Beside{url, root, +ats, ways} = beside
  (label(url, root) ++ ": locked at " ++ Nat.show(List.length(&2, At, ats)) ++ " versions, whose types do not mix") <>
    List.append(&2, String, at.lines(ats), ways.line(ways))

# the note: for each of these packages, its versions and how to have one
def lines(bs: List<&2, Beside>) -> List<&2, String>:
  match bs:
    case []:
      []
    case hd <> tl:
      List.append(&2, String, one.lines(hd), lines(tl))
