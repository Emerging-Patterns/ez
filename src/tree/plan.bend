# tree/plan: `ez tree` as a pure planner. It says which files it needs of the
# lock's packages (`asks`), and, over a World that has them (tree/world.bend),
# the lines to print and how the command ends (`plan`). It writes nothing
# (laws/TreeWritesNothing.bend).
#
# The tree is the project's dependencies, as ez.toml names them, and under
# each package the packages its own `.bend` files import, by hash or by a name
# the lock resolves, which are the ones `ez lock` walks to from it. The tools
# ez.toml pins come after, under a `[tools]` line: the project does not import
# them, but the lock holds a hub tool's packages too. A tool pinned in a git
# repo is locked by its own lock, so it is one line.
#
# The lock is read as it is, and whether it is up to date is `ez doctor`'s to
# say. A package the lock does not hold, such as a dependency no source
# imports, has a line that says so, since what it imports is not known. A
# locked package that is not under BEND_LIB is fetched first, as `cargo tree`
# downloads what it has to read (`step`), so the command works in a fresh
# clone; one that is still not there stops the command, and no line is
# printed (laws/TreeRefusedInPart.bend).
#
# The Effect, Plan and Outcome types are the lock's (lock/plan.bend), as for
# the other commands.
import Base
import ../toml/toml.bend as T
import ../lock/plan.bend as P
import ../lock/lock.bend as L
import ../lock/book.bend as Book
import ../ledger/manifest.bend as M
import ../pkg/pkg.bend as K
import ../share/say.bend as Say
import ./world.bend as TW
import ./walk.bend as Walk

# ---------------------------------------------------------------------------
# what is read of a package

# a file's question when it is a `.bend` file, ahead of the rest
def ask.put(bend: Bool, +hash: String, +at: String, rest: List<&2, TW.Ask>) -> List<&2, TW.Ask>:
  match bend:
    case True{}:
      TW.Ask{hash, at} <> rest
    case False{}:
      rest

# the `.bend` files of one package
def asks.pack(+hash: String, fs: List<&2, K.Item>) -> List<&2, TW.Ask>:
  match fs:
    case []:
      []
    case +h <> t:
      +at = K.file.at(h)
      ask.put(String.ends_with(at, ".bend"), hash, at, asks.pack(hash, t))

# the `.bend` files of every package
def asks.packs(ps: List<&2, L.Pack>) -> List<&2, TW.Ask>:
  match ps:
    case []:
      []
    case L.Pack{hash, _src, fs} <> t:
      List.append(&2, TW.Ask, asks.pack(hash, fs), asks.packs(t))

# every file `ez tree` reads, from the lock's text
def asks(lock: String) -> List<&2, TW.Ask>:
  asks.packs(L.packs(T.sects(T.parse(lock))))

# a file's text ahead of the rest, when it is the package's and is there
def text.put(hit: Bool, text: Maybe<&2, String>, rest: List<&2, String>) -> List<&2, String>:
  match hit text:
    case True{} Some{tx}:
      tx <> rest
    case True{} None{}:
      rest
    case False{} _:
      rest

# the texts of a package's files
def texts(fs: List<&2, TW.Seen>, +hash: String) -> List<&2, String>:
  match fs:
    case []:
      []
    case TW.Seen{+h, tx} <> t:
      text.put(String.eq(h, hash), tx, texts(t, hash))

# a package ahead of the rest when its file is not there
def lacks.put(text: Maybe<&2, String>, hash: String, rest: List<&2, String>) -> List<&2, String>:
  match text:
    case Some{_tx}:
      rest
    case None{}:
      hash <> rest

# the package of every file that is not there
def lacks(fs: List<&2, TW.Seen>) -> List<&2, String>:
  match fs:
    case []:
      []
    case TW.Seen{h, tx} <> t:
      lacks.put(tx, h, lacks(t))

# ---------------------------------------------------------------------------
# what a package is called

# where a git source is, with its tag, or its commit when it has none
def git.at(+url: String, +rev: String, +tag: String) -> String:
  url ++ " " ++ Bool.pick(String, String.is_empty(tag), Say.brief(rev), tag)

# a git package nobody named, which came along with one of its repository
# (lock/along.bend): its directory there, and where that is
def git.name(+root: String, +at: String) -> String:
  Bool.pick(String, String.eq(root, "."), at, root ++ " (" ++ at ++ ")")

# a git package's name in a ledger: the section's, and where the package comes
# from. One that came along is recorded under its hash, which is no name.
def dep.git(along: Bool, +name: String, +root: String, +at: String) -> String:
  Bool.pick(String, along, git.name(root, at), name ++ " (" ++ at ++ ")")

# a ledger's name for a package that has no hub name: the section's, and
# where the package comes from
def dep.names(+dep: M.Dep) -> List<&2, L.Name>:
  M.Dep{+name, +hash, _entry, src} = dep
  match src:
    case M.Hub{_nv}:
      L.ledger.name(dep)
    case M.Git{url, rev, tag, root, _nar, _vend}:
      [L.Name{dep.git(String.eq(name, hash), name, root, git.at(url, rev, tag)), hash}]
    case M.Member{path, _nv}:
      [L.Name{name ++ " (" ++ path ++ ")", hash}]

# every dependency's
def deps.names(ds: List<&2, M.Dep>) -> List<&2, L.Name>:
  match ds:
    case []:
      []
    case h <> t:
      List.append(&2, L.Name, dep.names(h), deps.names(t))

# a tool pinned in a git repo, which is no package of the lock and goes by
# its section's name
def tool.names(tool: M.Cli) -> List<&2, L.Name>:
  M.Cli{+name, _entry, _bin, src} = tool
  match src:
    case M.Git{url, rev, tag, _root, _nar, _vend}:
      [L.Name{name ++ " (" ++ git.at(url, rev, tag) ++ ")", name}]
    case _:
      []

# every git tool's
def tools.names(ts: List<&2, M.Cli>) -> List<&2, L.Name>:
  match ts:
    case []:
      []
    case h <> t:
      List.append(&2, L.Name, tool.names(h), tools.names(t))

# where a locked package is, for one that comes from git
def pack.names(pack: L.Pack) -> List<&2, L.Name>:
  L.Pack{hash, src, _fs} = pack
  match src:
    case L.Git{url, rev, _entry, root, _nar, tag}:
      [L.Name{git.name(root, git.at(url, rev, tag)), hash}]
    case _:
      []

# every locked git package's
def packs.names(ps: List<&2, L.Pack>) -> List<&2, L.Name>:
  match ps:
    case []:
      []
    case h <> t:
      List.append(&2, L.Name, pack.names(h), packs.names(t))

# a name when it is the package's, otherwise the rest's. The rest arrives as
# a thunk, so the first hit ends the scan.
def label.at(hit: Bool, name: String, rest: Unit -> String) -> String:
  match hit:
    case True{}:
      name
    case False{}:
      rest(Unit{})

# what a package is called: the first name the list has for it, or its hash
def label(ls: List<&2, L.Name>, +hash: String) -> String:
  match ls:
    case []:
      hash
    case L.Name{name, +h} <> t:
      label.at(String.eq(h, hash), name, _u => label(t, hash))

# ---------------------------------------------------------------------------
# the packages in order

# a package ahead of the rest, unless the rest has it
def once.put(dup: Bool, hash: String, rest: List<&2, String>) -> List<&2, String>:
  match dup:
    case True{}:
      rest
    case False{}:
      hash <> rest

# each package once
def once(ks: List<&2, String>) -> List<&2, String>:
  match ks:
    case []:
      []
    case +h <> +t:
      once.put(L.seen.holds(t, h), h, once(t))

# a package placed in a list in order, once the rest of that list has been
def ins.put(
  le: Bool,
  +hash: String,
  head: String,
  tail: List<&2, String>,
  rest: List<&2, String>
) -> List<&2, String>:
  match le:
    case True{}:
      hash <> (head <> tail)
    case False{}:
      head <> rest

# a package placed in a list in order of what they are called
def ins(+ls: List<&2, L.Name>, +hash: String, ks: List<&2, String>) -> List<&2, String>:
  match ks:
    case []:
      [hash]
    case +h <> +t:
      ins.put(String.is_le(label(ls, hash), label(ls, h)), hash, h, t, ins(ls, hash, t))

# packages in order of what they are called
def sort(+ls: List<&2, L.Name>, ks: List<&2, String>) -> List<&2, String>:
  match ks:
    case []:
      []
    case +h <> t:
      ins(ls, h, sort(ls, t))

# packages as the tree lists them: each once, in order of what they are
# called
def tidy(+ls: List<&2, L.Name>, ks: List<&2, String>) -> List<&2, String>:
  sort(ls, once(ks))

# ---------------------------------------------------------------------------
# the tree

# each locked package with the packages its files import
def graph(
  +ls: List<&2, L.Name>,
  +ns: List<&2, L.Name>,
  +fs: List<&2, TW.Seen>,
  hs: List<&2, String>
) -> List<&2, Walk.Node>:
  match hs:
    case []:
      []
    case +h <> t:
      Walk.Node{h, tidy(ls, L.kids.in(ns, texts(fs, h)))} <> graph(ls, ns, fs, t)

# the hashes of a list of dependencies
def deps.hashes(ds: List<&2, M.Dep>) -> List<&2, String>:
  match ds:
    case []:
      []
    case h <> t:
      M.dep.hash(h) <> deps.hashes(t)

# the package a hub name names in the lock, or the name itself when the lock
# does not resolve it
def hub.key(+ns: List<&2, L.Name>, +nv: String) -> String:
  +hash = L.name.find(ns, nv)
  Bool.pick(String, String.is_empty(hash), nv, hash)

# the package of every tool pinned by a hub name
def tools.hub(+ns: List<&2, L.Name>, nvs: List<&2, String>) -> List<&2, String>:
  match nvs:
    case []:
      []
    case h <> t:
      hub.key(ns, h) <> tools.hub(ns, t)

# the section's name of every tool pinned in a git repo
def tools.git(ts: List<&2, M.Cli>) -> List<&2, String>:
  match ts:
    case []:
      []
    case +h <> t:
      List.append(&2, String, Bool.pick(List<&2, String>, M.source.is_git(M.tool.source(h)),
        [M.tool.name(h)], []), tools.git(t))

# everything the lines are drawn from: the project's name, what each package
# is called, the project's dependencies, its hub tools and its git tools, the
# locked packages, and each of those with its imports
type View is Data:
  View{name: String, labels: List<&2, L.Name>, deps: List<&2, String>, hubs: List<&2, String>,
    gits: List<&2, String>, locked: List<&2, String>, graph: List<&2, Walk.Node>}

def view.of(+manifest: M.Manifest, +ss: List<&2, T.Sect>, +files: List<&2, TW.Seen>) -> View:
  M.Manifest{name, _e, _b, _h, _p, _v, +ds, +ts} = manifest
  +ns = L.names(ss)
  +ps = L.packs(ss)
  +hs = L.hashes(ss)
  +ls = List.append(&2, L.Name, deps.names(ds),
    List.append(&2, L.Name, ns, List.append(&2, L.Name, tools.names(ts), packs.names(ps))))
  View{name, ls, tidy(ls, deps.hashes(ds)), tidy(ls, tools.hub(ns, L.tool.hubs(ts))),
    tidy(ls, tools.git(ts)), hs, graph(ls, ns, files, hs)}

# the rows of the project's dependencies
def view.deps(view: View) -> List<&2, Walk.Row>:
  View{_name, _ls, deps, _hubs, _gits, _locked, gs} = view
  Walk.rows(deps, gs)

# the rows of its tools, those the lock holds packages of and then the others
def view.tools(view: View) -> List<&2, Walk.Row>:
  View{_name, _ls, _deps, hubs, gits, _locked, gs} = view
  Walk.rows(List.append(&2, String, hubs, gits), gs)

# ---------------------------------------------------------------------------
# the lines

# what a line says after the package: that its imports are above, or that the
# lock does not hold it. `known` are the packages the lock holds and the
# tools pinned in a git repo.
def mark(again: Bool, known: Bool) -> String:
  match again known:
    case True{} _:
      " (*)"
    case False{} True{}:
      ""
    case False{} False{}:
      " (not in " ++ TW.lockfile() ++ ")"

# a row as a line
def line(+ls: List<&2, L.Name>, +known: List<&2, String>, row: Walk.Row) -> String:
  Walk.Row{lead, _up, +hash, again} = row
  lead ++ label(ls, hash) ++ mark(again, L.seen.holds(known, hash))

# every row as a line, ahead of the rest
def lines(
  +ls: List<&2, L.Name>,
  +known: List<&2, String>,
  rs: List<&2, Walk.Row>,
  rest: List<&2, String>
) -> List<&2, String>:
  match rs:
    case []:
      rest
    case h <> t:
      line(ls, known, h) <> lines(ls, known, t, rest)

# the tools' lines under a line that says so, or nothing with no tools
def tools.lines(
  +ls: List<&2, L.Name>,
  +known: List<&2, String>,
  rs: List<&2, Walk.Row>,
  rest: List<&2, String>
) -> List<&2, String>:
  match rs:
    case []:
      rest
    case h <> t:
      "[tools]" <> lines(ls, known, h <> t, rest)

# whether any row leaves its imports to an earlier one
def marked(rs: List<&2, Walk.Row>) -> Bool:
  match rs:
    case []:
      False{}
    case Walk.Row{_lead, _up, _hash, again} <> t:
      +rest = marked(t)
      Bool.or(again, rest)

# what the mark means, when a line has one
def legend(any: Bool) -> List<&2, String>:
  Bool.pick(List<&2, String>, any, ["(*) what it imports is listed above"], [])

# every line said
def says(ls: List<&2, String>) -> List<&2, P.Effect>:
  match ls:
    case []:
      []
    case h <> t:
      P.Say{h} <> says(t)

# the project's name, its dependencies, its tools, and what the mark means
def view.lines(+view: View) -> List<&2, String>:
  View{name, +ls, _deps, _hubs, gits, locked, _gs} = view
  +ds = view.deps(view)
  +ts = view.tools(view)
  +known = List.append(&2, String, locked, gits)
  name <> lines(ls, known, ds,
    tools.lines(ls, known, ts, legend(Bool.or(marked(ds), marked(ts)))))

# ---------------------------------------------------------------------------
# the plan

# a list of packages by what they are called
def called(+ls: List<&2, L.Name>, ks: List<&2, String>) -> List<&2, String>:
  match ks:
    case []:
      []
    case h <> t:
      label(ls, h) <> called(ls, t)

# a refusal, which says nothing but why
def refuse(why: String) -> P.Plan:
  P.Plan{[], P.Refused{why}}

# the packages under BEND_LIB fetched before the plan, or the plan as it is
type Step is Data:
  Fetch{plan: P.Plan}
  Run{plan: P.Plan}

# the plan over a view. When a file of a locked package is not there the
# packages are fetched first, and the plan without them is a refusal.
def step.view(gone: List<&2, String>, +view: View) -> Step:
  match gone:
    case []:
      Run{P.Plan{says(view.lines(view)), P.Success{}}}
    case +h <> +t:
      View{_name, +ls, _deps, _hubs, _gits, _locked, _gs} = view
      Fetch{refuse("ez: BEND_LIB lacks " ++ String.join(called(ls, tidy(ls, h <> t)), ", ") ++
        "; run ez fetch")}

# the plan over a ledger that was read
def step.read(ledger: M.Read, +ss: List<&2, T.Sect>, +files: List<&2, TW.Seen>) -> Step:
  match ledger:
    case M.Bad{why}:
      Run{refuse("ez: " ++ M.show(M.Bad{why}))}
    case M.Good{m}:
      step.view(lacks(files), view.of(m, ss, files))

# the plan where there is an ez.toml, or not
def step.ledger(ledger: Maybe<&2, Book.Book>, +lock: String, +files: List<&2, TW.Seen>) -> Step:
  match ledger:
    case None{}:
      Run{refuse("ez: no ez.toml here; ez tree shows what a project depends on, and ez init makes one")}
    case Some{book}:
      step.read(Book.read(book), T.sects(T.parse(lock)), files)

# the plan, refused when a workspace's ledgers do not join
def step.joined(
  joined: Bool,
  ledger: Maybe<&2, Book.Book>,
  stop: String,
  +lock: String,
  +files: List<&2, TW.Seen>
) -> Step:
  match joined:
    case True{}:
      step.ledger(ledger, lock, files)
    case False{}:
      Run{refuse(stop)}

# what `ez tree` does on a World
def step(world: TW.World) -> Step:
  TW.World{ledger, +stop, +lock, +files} = world
  step.joined(String.is_empty(stop), ledger, stop, lock, files)

# a step's plan
def step.plan(st: Step) -> P.Plan:
  match st:
    case Fetch{pl}:
      pl
    case Run{pl}:
      pl

# `ez tree` over a World, once nothing more is fetched
def plan(world: TW.World) -> P.Plan:
  step.plan(step(world))
