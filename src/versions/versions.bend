# versions: the hub packages a project's program holds at more than one
# version, and the note that says so (laws/LockNamesDoubledPackages.bend). A
# library names the exact version of each package it imports, so a project and
# a library of it, or two of its libraries, can import different releases of a
# third. bend takes those for different packages: a value of a type from one is
# refused where the other's is expected, by a hash and not by a reason.
#
# A version is a `<name>@<version>` the lock resolves, or one ez.toml records
# for a dependency, whose files may import it by its hash. What counts is the
# project's own program: the packages its sources import, and those they
# import in their turn. A tool ez.toml pins is a program of its own, built
# from its own packages (laws/HubToolLocked.bend), so what only a tool
# imports is left out. A package with no name in either place, one a library
# imports by its hash or one taken from git, is no version of anything: ez
# does not guess that two such packages are releases of one. It still imports,
# so it can be named as what brings a version in.
#
# Everything here is read from what the lock was made from. Nothing is asked
# of the network for it.
import Base
import ../ledger/manifest.bend as M
import ../ledger/upgrade.bend as Up
import ../lock/up.bend as LU
import ../ez/named.bend as Named
import ../git/git.bend as Git
import ../pkg/pkg.bend as K
import ../lock/lock.bend as L
import ../lock/world.bend as W
import ../lock/plan.bend as P
import ../tree/plan.bend as TP
import ./beside.bend as B

# one version of a package the program holds more of: its name and hash,
# whether the project's own sources import it, and which of the program's
# packages do, by hash
type Version is Data:
  Version{name: L.Name, own: Bool, by: List<&2, String>}

# ---------------------------------------------------------------------------
# the program

# the packages the project's own sources import, by hash and by a name the
# lock resolves
def own(+fs: List<&2, W.Source>, +ns: List<&2, L.Name>) -> List<&2, String>:
  List.append(&2, String, P.roots(fs), L.name.hashes(ns, P.roots.named(fs)))

# the walk from them, over the texts each package's answer holds
def walked(+ns: List<&2, L.Name>, +fs: List<&2, W.Source>, +js: List<&2, W.Judged>) -> P.Walk:
  +qu = own(fs, ns)
  P.walk(P.walk.fuel(qu, js), [], ns, js, P.Walk{qu, [], [], ""})

# every package of the project's program
def reached(+ns: List<&2, L.Name>, +fs: List<&2, W.Source>, +js: List<&2, W.Judged>) -> List<&2, String>:
  P.packs.hashes(P.walk.packs(walked(ns, fs, js)))

# ---------------------------------------------------------------------------
# the names that are there twice

# whether two names are two versions of one package: the same name before
# the `@`, and not the same package
def rival(left: L.Name, right: L.Name) -> Bool:
  L.Name{+ln, +lh} = left
  L.Name{+rn, +rh} = right
  Bool.and(String.eq(Named.hub.part(ln), Named.hub.part(rn)), Bool.not(String.eq(lh, rh)))

# whether a list holds another version of a name's package
def rivals(ns: List<&2, L.Name>, +name: L.Name) -> Bool:
  match ns:
    case []:
      False{}
    case h <> t:
      L.any.step(rival(h, name), _u => rivals(t, name))

# a name ahead of the rest when it is kept
def keep(kept: Bool, name: L.Name, rest: List<&2, L.Name>) -> List<&2, L.Name>:
  match kept:
    case True{}:
      name <> rest
    case False{}:
      rest

# whether a list of names has one for this package
def is_named(ns: List<&2, L.Name>, +hash: String) -> Bool:
  match ns:
    case []:
      False{}
    case L.Name{_name, had} <> t:
      L.any.step(String.eq(had, hash), _u => is_named(t, hash))

# a name put with the rest, unless they have one for its package
def know(+name: L.Name, +ns: List<&2, L.Name>) -> List<&2, L.Name>:
  L.Name{_name, hash} = name
  keep(Bool.not(is_named(ns, hash)), name, ns)

# the names a lock has, and with them the ones ez.toml records for packages
# that are only imported by their hash
def known(more: List<&2, L.Name>, +ns: List<&2, L.Name>) -> List<&2, L.Name>:
  match more:
    case []:
      ns
    case h <> t:
      known(t, know(h, ns))

# the names a list holds another version of
def doubled(ns: List<&2, L.Name>, +all: List<&2, L.Name>) -> List<&2, L.Name>:
  match ns:
    case []:
      []
    case +h <> t:
      keep(rivals(all, h), h, doubled(t, all))

# the names whose package is one of these
def among(ns: List<&2, L.Name>, +rs: List<&2, String>) -> List<&2, L.Name>:
  match ns:
    case []:
      []
    case L.Name{nv, +hash} <> t:
      keep(L.seen.holds(rs, hash), L.Name{nv, hash}, among(t, rs))

# ---------------------------------------------------------------------------
# who imports them

# a package ahead of the rest when it is kept
def pack.keep(kept: Bool, hash: String, rest: List<&2, String>) -> List<&2, String>:
  match kept:
    case True{}:
      hash <> rest
    case False{}:
      rest

# whether a package imports another, by hash or by a name the lock resolves
def imports(+ns: List<&2, L.Name>, +js: List<&2, W.Judged>, +pack: String, +hash: String) -> Bool:
  L.seen.holds(L.kids.in(ns, P.pack.srcs(P.look(js, pack))), hash)

# the packages of a list that import one
def importers(
  ks: List<&2, String>,
  +ns: List<&2, L.Name>,
  +js: List<&2, W.Judged>,
  +hash: String
) -> List<&2, String>:
  match ks:
    case []:
      []
    case +h <> t:
      pack.keep(imports(ns, js, h, hash), h, importers(t, ns, js, hash))

# each name as a version, with what imports it
def imported(
  xs: List<&2, L.Name>,
  +ns: List<&2, L.Name>,
  +js: List<&2, W.Judged>,
  +mine: List<&2, String>,
  +rs: List<&2, String>
) -> List<&2, Version>:
  match xs:
    case []:
      []
    case L.Name{nv, +hash} <> t:
      Version{L.Name{nv, hash}, L.seen.holds(mine, hash), importers(rs, ns, js, hash)} <> imported(t, ns, js, mine, rs)

# the versions among some names, over the packages a walk came to. There are
# none when it came to one nobody read, as `ez doctor`'s may: what that one
# imports is not known, so what the others are imported by would be told in
# part.
def made(
  read: Bool,
  ds: List<&2, L.Name>,
  +ns: List<&2, L.Name>,
  +js: List<&2, W.Judged>,
  mine: List<&2, String>,
  +rs: List<&2, String>
) -> List<&2, Version>:
  match read:
    case True{}:
      +hs = among(ds, rs)
      imported(doubled(hs, hs), ns, js, mine, rs)
    case False{}:
      []

# the versions among some names of the lock that the program holds, once each
# of those names is known to have another version in the lock. A lock with no
# such name, as most are, has no program to walk.
def found(
  ds: List<&2, L.Name>,
  +ns: List<&2, L.Name>,
  +fs: List<&2, W.Source>,
  judged: Unit -> List<&2, W.Judged>
) -> List<&2, Version>:
  match ds:
    case []:
      []
    case h <> t:
      +js = judged(Unit{})
      +wk = walked(ns, fs, js)
      made(String.is_empty(P.walk.why(wk)), h <> t, ns, js, own(fs, ns), P.packs.hashes(P.walk.packs(wk)))

# every version of every hub package the program holds at more than one, over
# the lock's names, the project's sources and the lock's answers, judged
def versions(
  +ns: List<&2, L.Name>,
  +fs: List<&2, W.Source>,
  judged: Unit -> List<&2, W.Judged>
) -> List<&2, Version>:
  found(doubled(ns, ns), ns, fs, judged)

# ---------------------------------------------------------------------------
# what would leave one

# a version's `<name>@<version>`
def nv(version: Version) -> String:
  Version{name, _own, _by} = version
  L.Name{nv, _hash} = name
  nv

# whether the project's own sources import it
def is_own(version: Version) -> Bool:
  Version{_name, own, _by} = version
  own

# whether nothing but the project's own sources does
def is_alone(version: Version) -> Bool:
  Version{_name, own, by} = version
  Bool.and(own, List.is_empty(&2, String, by))

# the second version, when the project is all that imports the first and does
# not import the second
def turn.to(+left: Version, +right: Version) -> String:
  Bool.pick(String, Bool.and(is_alone(left), Bool.not(is_own(right))), nv(right), "")

# this version, or the other when there is none
def turn.or(none: Bool, one: String, other: String) -> String:
  Bool.pick(String, none, other, one)

# of two versions, the one the project can go to
def turn.pair(+left: Version, +right: Version) -> String:
  +one = turn.to(left, right)
  turn.or(String.is_empty(one), one, turn.to(right, left))

# of a version and the rest, the same when the rest is one
def turn.rest(rest: List<&2, Version>, +left: Version) -> String:
  match rest:
    case []:
      ""
    case +right <> more:
      Bool.pick(String, List.is_empty(&2, Version, more), turn.pair(left, right), "")

# the version of a package that is left alone once the project imports it, ""
# when moving the project does not do it
def turn(vs: List<&2, Version>) -> String:
  match vs:
    case []:
      ""
    case +left <> rest:
      turn.rest(rest, left)

# ---------------------------------------------------------------------------
# the versions, in words and by package

# words after the first of a row, the last after an `and`
def listed.rest(xs: List<&2, String>) -> String:
  match xs:
    case []:
      ""
    case h <> +t:
      Bool.pick(String, List.is_empty(&2, String, t), " and ", ", ") ++ h ++ listed.rest(t)

# words in a row
def listed(xs: List<&2, String>) -> String:
  match xs:
    case []:
      ""
    case h <> t:
      h ++ listed.rest(t)

# the name of what a version is of
def part(version: Version) -> String:
  Named.hub.part(nv(version))

# the name of every version's package
def parts(vs: List<&2, Version>) -> List<&2, String>:
  match vs:
    case []:
      []
    case h <> t:
      part(h) <> parts(t)

# a version ahead of the rest when it is kept
def keep.version(kept: Bool, version: Version, rest: List<&2, Version>) -> List<&2, Version>:
  match kept:
    case True{}:
      version <> rest
    case False{}:
      rest

# the versions of one package
def group(vs: List<&2, Version>, +name: String) -> List<&2, Version>:
  match vs:
    case []:
      []
    case +h <> t:
      keep.version(String.eq(part(h), name), h, group(t, name))

# what follows the `@` of every version
def numbers(vs: List<&2, Version>) -> List<&2, String>:
  match vs:
    case []:
      []
    case h <> t:
      K.word(String.split(nv(h), '@'), 1n) <> numbers(t)

# the versions the project's own sources import
def own.nvs(vs: List<&2, Version>) -> List<&2, String>:
  match vs:
    case []:
      []
    case +h <> t:
      List.append(&2, String, Bool.pick(List<&2, String>, is_own(h), [nv(h)], []), own.nvs(t))

# the packages that import a version other than this one
def behind(vs: List<&2, Version>, +newest: String) -> List<&2, String>:
  match vs:
    case []:
      []
    case Version{L.Name{+name, _hash}, _own, by} <> t:
      List.append(&2, String, Bool.pick(List<&2, String>, String.eq(name, newest), [], by), behind(t, newest))

# what packages are called
def labels(+ls: List<&2, L.Name>, hs: List<&2, String>) -> List<&2, String>:
  match hs:
    case []:
      []
    case +h <> t:
      TP.label(ls, h) <> labels(ls, t)

# the line of one version, with everything that imports it
def version.line(version: Version, +ls: List<&2, L.Name>) -> String:
  Version{L.Name{name, _hash}, own, by} = version
  "  " ++ name ++ " is imported by " ++ listed(List.append(&2, String, labels(ls, TP.tidy(ls, by)),
    Bool.pick(List<&2, String>, own, ["this project"], [])))

# every version's line
def version.lines(vs: List<&2, Version>, +ls: List<&2, L.Name>) -> List<&2, String>:
  match vs:
    case []:
      []
    case h <> t:
      version.line(h, ls) <> version.lines(t, ls)

# the version with the greatest number, which the others are behind
def newest(+name: String, vs: List<&2, Version>) -> String:
  name ++ "@" ++ Git.latest(numbers(vs))

# a ledger's dependencies
def deps(led: M.Read) -> List<&2, M.Dep>:
  match led:
    case M.Bad{_why}:
      []
    case M.Good{mm}:
      M.Manifest{_name, _entry, _bin, _hub, _pubas, _pubver, ds, _tools} = mm
      ds

# whether a dependency is a workspace member, whose package is made of the
# project's own files
def is_member(src: M.Source) -> Bool:
  match src:
    case M.Hub{_nv}:
      False{}
    case M.Git{_url, _rev, _tag, _root, _nar, _vend}:
      False{}
    case M.Member{_path, _nv}:
      True{}

# the packages of the workspace members a ledger depends on
def members(ds: List<&2, M.Dep>) -> List<&2, String>:
  match ds:
    case []:
      []
    case M.Dep{_name, hash, _entry, src} <> t:
      pack.keep(is_member(src), hash, members(t))

# the packages of a list that are not workspace members
def outside(hs: List<&2, String>, +ms: List<&2, String>) -> List<&2, String>:
  match hs:
    case []:
      []
    case +h <> t:
      pack.keep(Bool.not(L.seen.holds(ms, h)), h, outside(t, ms))

# each version with the workspace members left out of what imports it, since
# their files are the project's own sources
def trimmed(vs: List<&2, Version>, +ms: List<&2, String>) -> List<&2, Version>:
  match vs:
    case []:
      []
    case Version{name, own, by} <> t:
      Version{name, own, outside(by, ms)} <> trimmed(t, ms)

# ---------------------------------------------------------------------------
# how to have one, and whether the project can do anything about it

# one thing that has to happen for a package to be there once
type Step is Data:
  # the project imports this version
  Add{nv: String}
  # a dependency ez.toml names goes to a release that imports `want`
  Upgrade{name: String, want: String}
  # so do packages the project cannot move, which no command here does
  Await{names: List<&2, String>, want: String}

# a package that is there at more than one version, with its versions, and the
# ways to have one: each is what has to happen for it, and there is none when
# nothing is known to help
type Double is Data:
  Double{name: String, vs: List<&2, Version>, ways: List<&2, List<&2, Step>>}

# the command that does a step, "" for one no command does
def step.command(step: Step) -> String:
  match step:
    case Add{nv}:
      "ez add " ++ nv
    case Upgrade{name, _want}:
      "ez lock --upgrade --package " ++ name
    case Await{_names, _want}:
      ""

# whether a command does one of some steps
def steps.run(steps: List<&2, Step>) -> Bool:
  match steps:
    case []:
      False{}
    case h <> t:
      L.any.step(Bool.not(String.is_empty(step.command(h))), _u => steps.run(t))

# whether one of some ways has a step a command does
def ways.run(ways: List<&2, List<&2, Step>>) -> Bool:
  match ways:
    case []:
      False{}
    case h <> t:
      L.any.step(steps.run(h), _u => ways.run(t))

# whether the project can do anything about a package: whether a command
# stands in the line that says how to have one
def is_movable(double: Double) -> Bool:
  Double{_name, _vs, ways} = double
  ways.run(ways)

# the ledger's name for a package, "" for one it does not name
def key(ds: List<&2, M.Dep>, +hash: String) -> String:
  match ds:
    case []:
      ""
    case M.Dep{name, had, _entry, _src} <> t:
      L.name.at(String.eq(had, hash), name, _u => key(t, hash))

# whether `ez lock --upgrade` moves a dependency, asked for all of them or for
# this one: from git it does, and a hub one when it has a version to be newer
# than and, among all, the name of its package (`LU.follows`)
def moves(+src: M.Source, all: Bool, +name: String) -> Bool:
  Bool.or(M.source.is_git(src), Bool.not(String.is_empty(LU.follows(src, all, name))))

# whether the upgrade that just ran moved it, so there is nothing newer.
# `upgrade` is what `--package` named, "" for nothing, when there was one.
def was_moved(upgrade: Maybe<&2, String>, +src: M.Source, +name: String) -> Bool:
  match upgrade:
    case None{}:
      False{}
    case Some{+only}:
      Bool.and(Up.chosen(only, name), moves(src, String.is_empty(only), name))

# the name to upgrade a dependency by, "" when that does nothing for it
def upgrade.name(+src: M.Source, +name: String, upgrade: Maybe<&2, String>) -> String:
  Bool.pick(String, Bool.and(moves(src, False{}, name), Bool.not(was_moved(upgrade, src, name))), name, "")

# the name to upgrade a package by, "" for one ez.toml does not name
def upgrade.key(ds: List<&2, M.Dep>, +hash: String, +upgrade: Maybe<&2, String>) -> String:
  match ds:
    case []:
      ""
    case M.Dep{name, had, _entry, src} <> t:
      L.name.at(String.eq(had, hash), upgrade.name(src, name, upgrade), _u => upgrade.key(t, hash, upgrade))

# what a package is called when its version is not the point: the ledger's
# name for it, or its hub name without the version
def called(+ds: List<&2, M.Dep>, +ls: List<&2, L.Name>, +hash: String) -> String:
  +name = key(ds, hash)
  Bool.pick(String, String.is_empty(name), Named.hub.part(TP.label(ls, hash)), name)

# a dependency's upgrade ahead of the rest, when it has a name to go by
def upgrades.put(none: Bool, name: String, want: String, rest: List<&2, Step>) -> List<&2, Step>:
  match none:
    case True{}:
      rest
    case False{}:
      Upgrade{name, want} <> rest

# the upgrades that may leave only this version
def upgrades(
  hs: List<&2, String>,
  +ds: List<&2, M.Dep>,
  +want: String,
  +upgrade: Maybe<&2, String>
) -> List<&2, Step>:
  match hs:
    case []:
      []
    case h <> t:
      +name = upgrade.key(ds, h, upgrade)
      upgrades.put(String.is_empty(name), name, want, upgrades(t, ds, want, upgrade))

# what the packages no upgrade here moves are called
def stuck(
  hs: List<&2, String>,
  +ds: List<&2, M.Dep>,
  +ls: List<&2, L.Name>,
  +upgrade: Maybe<&2, String>
) -> List<&2, String>:
  match hs:
    case []:
      []
    case +h <> t:
      pack.keep(String.is_empty(upgrade.key(ds, h, upgrade)), called(ds, ls, h), stuck(t, ds, ls, upgrade))

# the step such packages are waited for in, when there are any
def await(names: List<&2, String>, want: String) -> List<&2, Step>:
  match names:
    case []:
      []
    case h <> t:
      [Await{h <> t, want}]

# what the packages behind have to do for the program to hold only this
# version
def needs.packs(
  +hs: List<&2, String>,
  +ds: List<&2, M.Dep>,
  +ls: List<&2, L.Name>,
  +want: String,
  +upgrade: Maybe<&2, String>
) -> List<&2, Step>:
  List.append(&2, Step, upgrades(hs, ds, want, upgrade), await(stuck(hs, ds, ls, upgrade), want))

# what the project has to do: import the newest, when it is behind
def needs.own(+mine: String, +want: String) -> List<&2, Step>:
  Bool.pick(List<&2, Step>, String.eq(mine, want), [], [Add{want}])

# the other way to one version: the project goes to the one its packages
# import, when that leaves one and is not what is needed anyway
def turn.way(+nv: String, +want: String) -> List<&2, List<&2, Step>>:
  Bool.pick(List<&2, List<&2, Step>>, Bool.or(String.is_empty(nv), String.eq(nv, want)), [], [[Add{nv}]])

# a way after the others, when something has to happen for it
def ways.put(needs: List<&2, Step>, others: List<&2, List<&2, Step>>) -> List<&2, List<&2, Step>>:
  match needs:
    case []:
      others
    case h <> t:
      List.append(&2, List<&2, Step>, others, [h <> t])

# the ways to have one version, once what the packages have to do is known.
# `mine` is the versions the project imports itself: none, one, which ez.toml
# has to record for `ez add` to replace it, or more, which gets no advice, as
# a project that imports two versions means to.
def ways(
  mine: List<&2, String>,
  packs: List<&2, Step>,
  other: String,
  +want: String,
  +led: M.Read
) -> List<&2, List<&2, Step>>:
  match mine:
    case []:
      ways.put(packs, [])
    case +one <> more:
      match more:
        case []:
          Bool.pick(List<&2, List<&2, Step>>, String.is_empty(L.name.find(L.ledger.names(led), one)), [],
            ways.put(List.append(&2, Step, needs.own(one, want), packs), turn.way(other, want)))
        case _ <> _:
          []

# whether some names have another version of this one's package
def others(ns: List<&2, L.Name>, +nv: String) -> Bool:
  match ns:
    case []:
      False{}
    case L.Name{+one, _hash} <> t:
      L.any.step(Bool.and(String.eq(Named.hub.part(one), Named.hub.part(nv)), Bool.not(String.eq(one, nv))),
        _u => others(t, nv))

# whether ez.toml records two versions of a package. That is somebody's
# choice (`ez add --rename`), and `ez add` would refuse to pick one.
def is_kept(ns: List<&2, L.Name>, +name: String) -> Bool:
  match ns:
    case []:
      False{}
    case L.Name{+nv, _hash} <> +t:
      L.any.step(Bool.and(String.eq(Named.hub.part(nv), name), others(t, nv)), _u => is_kept(t, name))

# no way to one version for a package kept at two
def ways.unkept(kept: Bool, ways: Unit -> List<&2, List<&2, Step>>) -> List<&2, List<&2, Step>>:
  match kept:
    case True{}:
      []
    case False{}:
      ways(Unit{})

# one package, its versions and how to have one
def double(
  +name: String,
  +vs: List<&2, Version>,
  +led: M.Read,
  +ls: List<&2, L.Name>,
  +upgrade: Maybe<&2, String>
) -> Double:
  +want = newest(name, vs)
  Double{name, vs, ways.unkept(is_kept(L.ledger.names(led), name),
    _u => ways(own.nvs(vs), needs.packs(TP.tidy(ls, behind(vs, want)), deps(led), ls, want, upgrade), turn(vs), want,
      led))}

# and every one of these packages
def doubles.of(
  names: List<&2, String>,
  +vs: List<&2, Version>,
  +led: M.Read,
  +ls: List<&2, L.Name>,
  +upgrade: Maybe<&2, String>
) -> List<&2, Double>:
  match names:
    case []:
      []
    case +h <> t:
      double(h, group(vs, h), led, ls, upgrade) <> doubles.of(t, vs, led, ls, upgrade)

# what packages are called: as ez.toml has them, or by the lock's names
def naming(led: M.Read, ns: List<&2, L.Name>) -> List<&2, L.Name>:
  List.append(&2, L.Name, TP.deps.names(deps(led)), ns)

# every package that is there at more than one version. `upgrade` is what
# `--package` named, when the pins were just moved to the newest.
def doubles(
  +vs: List<&2, Version>,
  +led: M.Read,
  +ns: List<&2, L.Name>,
  +upgrade: Maybe<&2, String>
) -> List<&2, Double>:
  +our = trimmed(vs, members(deps(led)))
  doubles.of(P.names.once(parts(our), []), our, led, naming(led, ns), upgrade)

# a package ahead of the rest when it is kept
def double.keep(kept: Bool, one: Double, rest: List<&2, Double>) -> List<&2, Double>:
  match kept:
    case True{}:
      one <> rest
    case False{}:
      rest

# the ones the project can do something about
def movable(ds: List<&2, Double>) -> List<&2, Double>:
  match ds:
    case []:
      []
    case +h <> t:
      double.keep(is_movable(h), h, movable(t))

# ---------------------------------------------------------------------------
# the note

# a command as the note writes it
def step.quoted(step: Step) -> String:
  "`" ++ step.command(step) ++ "`"

# what packages that are waited for have to be
def await.words(names: List<&2, String>, want: String) -> String:
  match names:
    case []:
      ""
    case h <> t:
      match t:
        case []:
          "a newer " ++ h ++ " that imports " ++ want
        case n <> more:
          "newer releases of " ++ listed(h <> (n <> more)) ++ " that import " ++ want

# what one step is, in words
def step.words(+step: Step) -> String:
  match step:
    case Add{+nv}:
      step.quoted(Add{nv})
    case Upgrade{+name, +want}:
      step.quoted(Upgrade{name, want}) ++ " if a newer " ++ name ++ " imports " ++ want
    case Await{names, want}:
      await.words(names, want)

# what every step is
def steps.words(steps: List<&2, Step>) -> List<&2, String>:
  match steps:
    case []:
      []
    case +h <> t:
      step.words(h) <> steps.words(t)

# what every way is
def ways.words(ways: List<&2, List<&2, Step>>) -> List<&2, String>:
  match ways:
    case []:
      []
    case h <> t:
      String.join(steps.words(h), " and ") <> ways.words(t)

# the line that says how to have one version, when there is a way
def ways.line(ways: List<&2, List<&2, Step>>) -> List<&2, String>:
  match ways:
    case []:
      []
    case h <> t:
      ["  to have one: " ++ String.join(ways.words(h <> t), ", or ")]

# what is said of one package
def double.lines(double: Double, +ls: List<&2, L.Name>) -> List<&2, String>:
  Double{name, +vs, ways} = double
  (name ++ ": locked at " ++ Nat.show(List.length(&2, Version, vs)) ++ " versions, whose types do not mix") <>
    List.append(&2, String, version.lines(vs, ls), ways.line(ways))

# the note: for each of these packages, its versions, what imports each, and
# how to have one
def lines(ds: List<&2, Double>, +ls: List<&2, L.Name>) -> List<&2, String>:
  match ds:
    case []:
      []
    case h <> t:
      List.append(&2, String, double.lines(h, ls), lines(t, ls))

# ---------------------------------------------------------------------------
# when it is said

# a plan with lines said after everything it does
def with(pl: P.Plan, ls: List<&2, String>) -> P.Plan:
  P.Plan{es, outcome} = pl
  P.Plan{List.append(&2, P.Effect, es, P.says.of(ls, [])), outcome}

# the project's sources as the lock's plan leaves them
def files(world: W.World) -> List<&2, W.Source>:
  W.World{args, ledger, listing, _rs, ups} = world
  P.listing.files(W.listing.of(W.next(args, ledger, ups), listing))

# the lock's answers as its walk reads them (`P.open.of`)
def judged(world: W.World) -> List<&2, W.Judged>:
  W.World{args, ledger, _listing, rs, ups} = world
  P.lean(P.scan(W.replies.of(W.next(args, ledger, ups), rs)))

# the names of a lock's text and of the ledger it goes with
def names(led: M.Read, text: String) -> List<&2, L.Name>:
  known(L.ledger.names(led), L.names.read(text))

# what `--package` named, "" for nothing, when the command is an upgrade
def upgrade.of(world: W.World) -> Maybe<&2, String>:
  W.World{args, _ledger, _listing, _rs, _ups} = world
  W.Args{up, only, _here} = args
  Bool.pick(Maybe<&2, String>, up, Some{only}, None{})

# the note over a lock's text, of the packages the project can do something
# about. Of the others a command that has other work would say on every change
# to the lock what nobody there can change; `ez doctor` names them.
def told.of(+text: String, +world: W.World, +upgrade: Maybe<&2, String>) -> List<&2, String>:
  +led = P.ledger.next(world)
  +ns = names(led, text)
  List.append(&2, String,
    lines(movable(doubles(versions(ns, files(world), _u => judged(world)), led, ns, upgrade)), naming(led, ns)),
    B.lines(B.movable(B.all(deps(led)))))

# the note over the lock's text, with the commands an upgrade of this World
# leaves
def told(+text: String, +world: W.World) -> List<&2, String>:
  told.of(text, world, upgrade.of(world))

# nothing when the lock is written as it was, so `ez lock` over a project
# nothing changed in says nothing, as it always did
def noted.changed(same: Bool, note: Unit -> List<&2, String>) -> List<&2, String>:
  match same:
    case True{}:
      []
    case False{}:
      note(Unit{})

# nothing when no lock is written, as when the command refuses
def noted.wrote(wrote: P.Wrote, was: String, +world: W.World) -> List<&2, String>:
  match wrote:
    case P.Kept{}:
      []
    case P.Put{+text}:
      noted.changed(String.eq(text, was), _u => told(text, world))

# the note a command that writes the lock at `path` ends with, once its plan
# is made on this World and the lock there holds `was`, "" when there is none
def noted(was: String, +path: String, +world: W.World, pl: P.Plan) -> List<&2, String>:
  noted.wrote(P.put.plan(pl, path), was, world)

# the note over a lock that was written, for an upgrade that went on as the
# plain lock of this World
def left.wrote(wrote: P.Wrote, was: String, +world: W.World, +only: String) -> List<&2, String>:
  match wrote:
    case P.Kept{}:
      []
    case P.Put{+text}:
      noted.changed(String.eq(text, was), _u => told.of(text, world, Some{only}))
