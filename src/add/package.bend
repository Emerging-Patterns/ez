# add/package: the package an `ez add` is of (laws/AddTakesOnePackage.bend).
# A repository can hold several: the one its own ez.toml names, and one in
# every directory whose ez.toml has a `[package] name`. An add takes one of
# them: the one `--package` names, else the one in whose directory the entry
# file given is, else the one at the top.
#
# This is a stage ahead of add/plan.bend, which plans an add of one entry
# file. It settles what that plan is asked for: the ref, which for a package
# named is the newest of its own tags, `<name>-v1.2.0`, when it has one; the
# entry, which is the package's own; and the name it goes by in ez.toml, so
# two packages of a repository stand beside each other. The add then goes on
# as if those had been typed. A repository that holds only the package at its
# top is left as it was asked for.
#
# It asks git what the plan would ask, and the plan finds the answers in the
# World, so nothing is asked twice.
import Base
import ../ez/named.bend as Named
import ../ez/target.bend as Tgt
import ../git/git.bend as Git
import ../ledger/manifest.bend as M
import ../lock/up.bend as Up
import ../pkg/path.bend as Path
import ../pkg/pkg.bend as K
import ../ws/workspace.bend as W
import ./plan.bend as AP
import ./world.bend as A

# what the add does next: goes on with this World, asks git, or refuses
type Step is Data:
  Go{world: A.World}
  Ask{asks: List<&2, Up.Ask>}
  Stop{why: String}

# ---------------------------------------------------------------------------
# the packages of a checkout

# a package in front of the rest, unless it has no name
def nested.named(none: Bool, own: W.Ledger, rest: List<&2, W.Ledger>) -> List<&2, W.Ledger>:
  match none:
    case True{}:
      rest
    case False{}:
      own <> rest

def nested.of(got: Maybe<&2, W.Ledger>, rest: List<&2, W.Ledger>) -> List<&2, W.Ledger>:
  match got:
    case None{}:
      rest
    case Some{+own}:
      nested.named(String.is_empty(W.ledger.name(own)), own, rest)

# a file in front of the rest, read when its path is an ez.toml's
def nested.at(
  dir: Maybe<&2, List<&2, String>>,
  +at: String,
  +text: String,
  rest: List<&2, W.Ledger>
) -> List<&2, W.Ledger>:
  match dir:
    case None{}:
      rest
    case Some{_ds}:
      nested.of(W.ledger.of(at, text), rest)

# every package of a checkout but the one at its top, in the order its files
# are listed
def nested(fs: List<&2, K.Source>) -> List<&2, W.Ledger>:
  match fs:
    case []:
      []
    case K.Source{+at, +text} <> tl:
      nested.at(W.cut(W.segs.of(at), "ez.toml"), at, text, nested(tl))

# the package at the top of the checkout, "" its name when it gives none
def top(+world: A.World) -> W.Ledger:
  W.Ledger{[], AP.pkg(world), False{}}

# whether a directory is a path or above it, segment by segment
def above(ds: List<&2, String>, ss: List<&2, String>) -> Bool:
  match ds ss:
    case Nil{} _:
      True{}
    case Con{_d, _dt} Nil{}:
      False{}
    case Con{dd, dt} Con{ss, st}:
      rest = above(dt, st)
      Bool.and(String.eq(dd, ss), rest)

# the package nearest above a path, among these and the one known so far
def near(ls: List<&2, W.Ledger>, +path: List<&2, String>, +best: W.Ledger) -> W.Ledger:
  match ls:
    case []:
      best
    case +hd <> tl:
      near(tl, path, Bool.pick(W.Ledger, Bool.and(above(W.ledger.dir(hd), path),
        above(W.ledger.dir(best), W.ledger.dir(hd))), hd, best))

# the package an entry file is of: the one in the nearest directory above it
def home(+world: A.World, +entry: String) -> W.Ledger:
  near(nested(AP.files(world)), W.segs.of(Path.norm(entry)), top(world))

def find.pick(hit: Bool, own: W.Ledger, rest: Unit -> Maybe<&2, W.Ledger>) -> Maybe<&2, W.Ledger>:
  match hit:
    case True{}:
      Some{own}
    case False{}:
      rest(Unit{})

# the first of these packages with this name
def find(ls: List<&2, W.Ledger>, +name: String) -> Maybe<&2, W.Ledger>:
  match ls:
    case []:
      None{}
    case +hd <> tl:
      find.pick(String.eq(W.ledger.name(hd), name), hd, _u => find(tl, name))

# every package of a checkout, the one at its top first
def all(+world: A.World) -> List<&2, W.Ledger>:
  nested.named(String.is_empty(AP.pkg(world)), top(world), nested(AP.files(world)))

# the entry a package is walked from: its ez.toml's, under its directory. The
# one at the top is left to the add, which reads the same ez.toml.
def entry.at(+world: A.World, ds: List<&2, String>) -> String:
  match ds:
    case []:
      ""
    case +hd <> +tl:
      +dir = W.segs.text(hd <> tl)
      Path.join(dir, Git.entry.maybe(K.look(AP.files(world), dir ++ "/ez.toml")))

# the entry a package of the checkout is walked from, "" for the one at the
# top
def entry(+world: A.World, +own: W.Ledger) -> String:
  entry.at(world, W.ledger.dir(own))

# ---------------------------------------------------------------------------
# the name it goes by

# the name a package goes by in a ledger that does not have it yet: its own,
# when that is a TOML bare key, else its directory's, else its repository's
def called(+own: W.Ledger, +fresh: String) -> String:
  +leaf = Named.leaf(W.segs.text(W.ledger.dir(own)))
  Named.own(W.ledger.name(own), Bool.pick(String, String.is_empty(leaf), fresh, leaf))

# whether a dependency's entry file, when the checkout has it, is of this
# package, and otherwise whether the dependency goes by its name: a package
# that moved to another directory keeps its section
def same.at(got: Maybe<&2, String>, +world: A.World, +own: W.Ledger, +dep: M.Dep) -> Bool:
  match got:
    case Some{_text}:
      W.segs.eq(W.ledger.dir(home(world, M.dep.entry(dep))), W.ledger.dir(own))
    case None{}:
      String.eq(M.dep.name(dep), called(own, A.fresh(world)))

# whether the ledger records this package under a dependency
def same(+world: A.World, +own: W.Ledger, +dep: M.Dep) -> Bool:
  Bool.and(Named.from(M.source.dep(dep), A.url(world)),
    same.at(K.look(AP.files(world), Path.norm(M.dep.entry(dep))), world, own, dep))

# every name the ledger gives this package, in document order
def mine(ds: List<&2, M.Dep>, +world: A.World, +own: W.Ledger) -> List<&2, String>:
  match ds:
    case []:
      []
    case +hd <> tl:
      Named.names.put(same(world, own, hd), M.dep.name(hd), mine(tl, world, own))

# whether the ledger records no other package of the repository
def alone(ds: List<&2, M.Dep>, +world: A.World, +own: W.Ledger) -> Bool:
  match ds:
    case []:
      True{}
    case +hd <> tl:
      rest = alone(tl, world, own)
      Bool.and(Bool.or(Bool.not(Named.from(M.source.dep(hd), A.url(world))), same(world, own, hd)), rest)

# the first of the names the ledger gives a package, else the one it goes by
def key(ns: List<&2, String>, called: String) -> String:
  match ns:
    case []:
      called
    case hd <> _tl:
      hd

# whether a section of the ledger is this package's to write: there is none,
# or it is of this package
def free(+world: A.World, +own: W.Ledger, +section: M.Dep) -> Bool:
  Bool.or(String.is_empty(M.dep.name(section)), same(world, own, section))

# ---------------------------------------------------------------------------
# going on

# why a package is not added under a name another dependency has. A member of
# the workspace is never replaced, so it is refused as add/plan.bend does.
def taken.why(member: Bool, +key: String) -> String:
  match member:
    case True{}:
      Named.taken.why(True{}, True{}, key, "")
    case False{}:
      "ez: ez.toml already has a deps." ++ key ++ ", which is another package; put this one in its place with " ++
        "--rename " ++ key ++ ", or give --rename a new name to keep both"

# the add goes on under the name its package goes by, once it is known that
# no other dependency has it
def go.free(free: Bool, +entry: String, +key: String, +world: A.World) -> Step:
  match free:
    case True{}:
      Go{A.settled(world, entry, key)}
    case False{}:
      Stop{taken.why(Named.member(A.deps(world), key), key)}

# a package that is the only one of its repository in the ledger, at the top,
# is named as an add of a repository with one package is
def go.lone(lone: Bool, +entry: String, +key: String, +own: W.Ledger, +world: A.World) -> Step:
  match lone:
    case True{}:
      Go{A.settled(world, entry, "")}
    case False{}:
      go.free(free(world, own, M.find(A.deps(world), key)), entry, key, world)

# a package the ledger records more than once is refused, as it says not
# which to replace
def go.open(open: Bool, +names: List<&2, String>, +entry: String, +own: W.Ledger, +world: A.World) -> Step:
  match open:
    case True{}:
      Stop{Named.open.why(A.url(world), names)}
    case False{}:
      go.lone(Bool.and(List.is_empty(&2, String, W.ledger.dir(own)), alone(A.deps(world), world, own)),
        entry, key(names, called(own, A.fresh(world))), own, world)

# the package, once it is known whether `--rename` names it
def go.named(renamed: Bool, +entry: String, +own: W.Ledger, +world: A.World) -> Step:
  match renamed:
    case True{}:
      Go{A.settled(world, entry, "")}
    case False{}:
      +names = mine(A.deps(world), world, own)
      go.open(Named.open(names, ""), names, entry, own, world)

# the add goes on with this package, walked from this entry, "" for the one
# the checkout names
def go(+entry: String, +own: W.Ledger, +world: A.World) -> Step:
  go.named(Bool.not(String.is_empty(A.rename(world))), entry, own, world)

# ---------------------------------------------------------------------------
# which package

# the names of packages, as they are said
def names(ls: List<&2, W.Ledger>) -> String:
  String.join(W.names.of(ls), ", ")

# the packages a checkout has, said after one it does not have
def has.why(ls: List<&2, W.Ledger>) -> String:
  match ls:
    case []:
      "; no ez.toml in it names one"
    case hd <> tl:
      "; it has " ++ names(hd <> tl)

# why a repository has no package of the name asked for
def none.why(+world: A.World, +name: String) -> String:
  "ez: " ++ A.url(world) ++ " at " ++ AP.rev(world) ++ " has no package named " ++ name ++ has.why(all(world))

# the package `--package` names
def asked(got: Maybe<&2, W.Ledger>, +name: String, +world: A.World) -> Step:
  match got:
    case None{}:
      Stop{none.why(world, name)}
    case Some{+own}:
      go(entry(world, own), own, world)

# the package at the top, when there is one to walk
def topmost(there: Bool, +world: A.World) -> Step:
  match there:
    case True{}:
      go("", top(world), world)
    case False{}:
      Stop{"ez: " ++ A.url(world) ++ " has no package at its top; name one with --package: " ++
        names(all(world))}

# whether the checkout has the entry its own ez.toml names
def has.entry(got: Maybe<&2, String>) -> Bool:
  match got:
    case None{}:
      False{}
    case Some{_text}:
      True{}

# whether there is a package at the top to add: ez.toml names one, or the
# checkout has the entry
def topped(+world: A.World) -> Bool:
  Bool.or(Bool.not(String.is_empty(AP.pkg(world))),
    has.entry(K.look(AP.files(world), Path.norm(AP.entry(world)))))

# with no `--package`, the package of the entry given, or the one at the top
def unasked(none: Bool, +world: A.World) -> Step:
  match none:
    case True{}:
      topmost(topped(world), world)
    case False{}:
      go(A.entry.arg(world), home(world, A.entry.arg(world)), world)

# a repository that holds only the package at its top is added as it was
# asked for
def lone(lone: Bool, +world: A.World) -> Step:
  match lone:
    case True{}:
      Go{world}
    case False{}:
      unasked(String.is_empty(A.entry.arg(world)), world)

# the package `--package` names, or, with none, the one the add takes
def chosen(none: Bool, +name: String, +world: A.World) -> Step:
  match none:
    case True{}:
      lone(List.is_empty(&2, W.Ledger, nested(AP.files(world))), world)
    case False{}:
      asked(find(all(world), name), name, world)

# ---------------------------------------------------------------------------
# the checkout it is looked for in

# the checkout is asked for as the plan asks for it
def standing(verdict: AP.Verdict, +name: String, +world: A.World) -> Step:
  match verdict:
    case AP.Go{}:
      chosen(String.is_empty(name), name, world)
    case AP.Pending{qs}:
      Ask{AP.asks.of(qs, A.from(world))}
    case AP.Stop{why}:
      Stop{why}

# the package looked for in the checkout at the World's ref
def at(+name: String, +world: A.World) -> Step:
  standing(AP.decide.tip(AP.tip(world), world), name, world)

# what follows a prefix, once it is known whether its first letter is the
# text's
def after.step(same: Bool, rest: Unit -> Maybe<&2, String>) -> Maybe<&2, String>:
  match same:
    case True{}:
      rest(Unit{})
    case False{}:
      None{}

# what follows a prefix, when a text starts with it
def after(pre: String, text: String) -> Maybe<&2, String>:
  match pre text:
    case SNil{} tt:
      Some{tt}
    case SCon{_c, _cs} SNil{}:
      None{}
    case SCon{cc, cs} SCon{dd, ds}:
      after.step(Char.is_eq(cc, dd), _u => after(cs, ds))

# a version in front of the rest, when there is one
def versions.put(got: Maybe<&2, String>, rest: List<&2, String>) -> List<&2, String>:
  match got:
    case Some{ver}:
      ver <> rest
    case None{}:
      rest

# what follows `<name>-` in every tag that starts so
def versions(tags: List<&2, String>, +pre: String) -> List<&2, String>:
  match tags:
    case []:
      []
    case hd <> tl:
      versions.put(after(pre, hd), versions(tl, pre))

# a package's tag for a version, "" for none
def tag(none: Bool, pre: String, ver: String) -> String:
  match none:
    case True{}:
      ""
    case False{}:
      pre ++ ver

# the newest of a package's own tags: `<name>-` and the version `Git.choose`
# takes, "" when no tag of it is a version
def newest(+name: String, +tags: List<&2, String>) -> String:
  +ver = Git.choose(versions(tags, name ++ "-"))
  tag(String.is_empty(ver), name ++ "-", ver)

# the package at its newest tag, or at the ref the repository gives when it
# has no tag of its own
def tagged(tags: Up.Said, +name: String, +world: A.World) -> Step:
  match tags:
    case Up.Said{text}:
      at(name, A.aimed(world, A.target(world), newest(name, Git.tag.names(Git.rows(String.lines(text))))))
    case Up.Unsaid{why}:
      Stop{why}
    case Up.Unasked{_ask}:
      Ask{AP.asks.of([AP.QTags{}], A.from(world))}

# a package named with no ref is looked for at its own newest tag
def reffed(own: Bool, +name: String, +world: A.World) -> Step:
  match own:
    case True{}:
      tagged(AP.said(world, AP.QTags{}), name, world)
    case False{}:
      at(name, world)

# ---------------------------------------------------------------------------
# the step

# `--package` and an entry file each say which package, so only one is given
def step.both(both: Bool, +name: String, +world: A.World) -> Step:
  match both:
    case True{}:
      Stop{"ez: --package " ++ name ++ " names the package, and " ++ A.entry.arg(world) ++
        " an entry file; give one of them"}
    case False{}:
      reffed(Bool.and(Bool.not(String.is_empty(name)), String.is_empty(A.ref(world))), name, world)

# an add that is planned as it was given: with a `--rename` and no
# `--package`, or a `--rename` the ledger alone refuses
def step.given(given: Bool, +name: String, +world: A.World) -> Step:
  match given:
    case True{}:
      Go{world}
    case False{}:
      step.both(Bool.and(Bool.not(String.is_empty(name)), Bool.not(String.is_empty(A.entry.arg(world)))), name, world)

# whether a target names a place to take a package from
def placed(place: Tgt.Place) -> Bool:
  match place:
    case Tgt.Bad{_why}:
      False{}
    case Tgt.Local{_path}:
      True{}
    case Tgt.Remote{_url, _slug}:
      True{}

# a git or path target. One that names nothing is refused by the plan.
def step.place(placed: Bool, +name: String, +world: A.World) -> Step:
  match placed:
    case False{}:
      Go{world}
    case True{}:
      step.given(Bool.and(Bool.not(String.is_empty(A.rename(world))),
        Bool.or(String.is_empty(name), Bool.not(String.is_empty(AP.early(world))))), name, world)

# a ledger that does not read is refused by the plan
def step.read(read: M.Read, +name: String, +world: A.World) -> Step:
  match read:
    case M.Bad{_why}:
      Go{world}
    case M.Good{_mm}:
      step.place(placed(A.place(world)), name, world)

# a hub package is a package of its own
def step.hub(none: Bool, +name: String, +world: A.World) -> Step:
  match none:
    case True{}:
      Go{world}
    case False{}:
      Stop{"ez: --package " ++ name ++ " names a package of a repository, and " ++ A.target(world) ++
        " is a hub package"}

def step.of(hub: Bool, +name: String, +world: A.World) -> Step:
  match hub:
    case True{}:
      step.hub(String.is_empty(name), name, world)
    case False{}:
      step.read(A.read(world), name, world)

# what an `ez add` with this `--package`, "" for none, does next on a World
def step(+name: String, +world: A.World) -> Step:
  step.of(A.named(world), name, world)

# the adds a line asks for: one of each package, or none, and why
type Wanted is Data:
  Each{names: List<&2, String>}
  Refused{why: String}

# one name for several packages is refused, since the second would take the
# first one's place
def wanted.named(clash: Bool, names: List<&2, String>, +rename: String) -> Wanted:
  match clash:
    case True{}:
      Refused{"ez: --rename " ++ rename ++ " names one package; add each with its own"}
    case False{}:
      Each{names}

# the packages an add is of, "" standing for the one it takes with no
# `--package`
def wanted(names: List<&2, String>, +rename: String) -> Wanted:
  match names:
    case []:
      Each{[""]}
    case hd <> []:
      Each{[hd]}
    case hd <> nx <> tl:
      wanted.named(Bool.not(String.is_empty(rename)), hd <> nx <> tl, rename)
