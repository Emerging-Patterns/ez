# lock/open: the asks a plain `ez lock` resolves (laws/OpenAskResolved.bend).
# ez.toml says what was asked for and ez.lock.toml what it resolved to
# (lock/book.bend). An ask with no pin of its own that the lock holds none for
# is open: it was just written, or its version, tag or repo was edited. `ez
# lock` resolves each one the way `ez add` would from the command line, and no
# other, and the lock it then writes holds the pin. `ez add` and `ez remove`
# resolve them here too, before they plan their edit (ws/opened.bend).
#
# What an ask resolves to is a record like the lock's. It is put in front of
# the records the lock holds, and ez.toml is read with the whole list, so an
# ask reads with what was just found by the same rule it reads with a lock by
# (`Book.read`), and the next command, which finds the pin in the lock, reads
# the same ledger.
#
# Like the upgrade's (lock/up.bend) this half of the planner is pure: it reads
# the answers it has, and returns the questions it still has, a refusal, or
# the ledger the lock is made from. A hub package's name is asked of the hub,
# and then its manifest, for the entry. A git ask is a ref, asked of the
# remote unless it is a commit, and then the checkout there, walked from the
# entry asked for or the package's own. The checkout is the lock's answer for
# that package too, so it is not cloned twice.
#
# One checkout can have three names. The walk's is today's; bend named a
# package without its README before 2.0.40, and without its LICENSE files too
# before 2.0.27. A lock keeps the name it was given (world.bend, `git.rule`),
# but an open ask has no lock to read it from. The project does say it: its
# import lines name the package by hash. So the committed sources are asked
# for, and the package takes the first of its names they import
# (laws/LostNameReadFromImports.bend).
#
# A tool with neither a tag nor a commit names nothing to resolve, and is left
# for the lock to refuse (share/pin.bend).
import Base
import ./lock.bend as L
import ./book.bend as Book
import ./up.bend as Up
import ../ledger/manifest.bend as M
import ../git/git.bend as Git
import ../pkg/pkg.bend as K
import ../pkg/path.bend as Path
import ../pkg/entry.bend as Ent
import ../ez/named.bend as Named
import ../hub/hub.bend as Web

# ---------------------------------------------------------------------------
# what is open

# whether a tool is one the lock resolves: it holds no pin, and names a repo
# and a tag or a commit
def tool.open(source: M.Source) -> Bool:
  +src = source
  Bool.and(Bool.not(Book.source.whole(src)),
    Bool.not(Bool.and(String.is_empty(M.source.rev(src)), String.is_empty(M.source.tag(src)))))

# whether no tool of a list is
def tools.closed(ts: List<&2, M.Cli>) -> Bool:
  match ts:
    case []:
      True{}
    case hd <> tl:
      +rest = tools.closed(tl)
      Bool.and(Bool.not(tool.open(M.tool.source(hd))), rest)

# whether a ledger read with its pins has nothing open. One that does not
# parse has nothing to resolve.
def closed(asks: M.Read) -> Bool:
  match asks:
    case M.Bad{_why}:
      True{}
    case M.Good{M.Manifest{_n, _e, _b, _h, _pa, _pv, ds, ts}}:
      Bool.and(String.is_empty(Book.open(ds)), tools.closed(ts))

# ---------------------------------------------------------------------------
# one dependency

# what was found for one ask: nothing, because it is not open; its record,
# with what a person is told and the tree that was checked out for it; a
# question still to ask; or why it cannot be resolved
type Res is Data:
  Idle{}
  Got{rec: M.Dep, says: List<&2, String>, trees: List<&2, Up.Laid>}
  Want{ask: Up.Ask}
  No{why: String}

# a section as a person finds it in ez.toml
def label(+name: String) -> String:
  "deps." ++ name

# what a person is told a hub package's name is
def hub.says(+nv: String, +hash: String) -> List<&2, String>:
  [nv ++ " is " ++ hash]

# where a git ask is pinned: the commit it gave, or its tag and the commit
def at(+source: M.Source, +rev: String) -> String:
  Bool.pick(String, String.is_empty(M.source.rev(source)), M.source.tag(source) ++ " (" ++ rev ++ ")", rev)

# what a person is told of a git dependency, whose import lines name its hash
def dep.says(+asked: M.Dep, +hash: String, +rev: String) -> List<&2, String>:
  [label(M.dep.name(asked)) ++ " is " ++ hash ++ " at " ++ at(M.source.dep(asked), rev)]

# and of a tool
def tool.says(+asked: M.Cli, +rev: String) -> List<&2, String>:
  ["tools." ++ M.tool.name(asked) ++ " is at " ++ at(M.tool.source(asked), rev)]

# a record, taken only when it answers the ask
def dep.fit(fits: Bool, +name: String, rec: M.Dep, says: List<&2, String>, trees: List<&2, Up.Laid>) -> Res:
  match fits:
    case True{}:
      Got{rec, says, trees}
    case False{}:
      No{"ez: " ++ label(name) ++
        " gives an entry, a root or a narHash its package does not have, or a rev that is not a full commit"}

# a hub package's manifest, which has to be the one its hash names, and has to
# hold the entry that was asked for
def hub.held(held: Bool, +dir: String, +asked: M.Dep, +hash: String, +nv: String, +entry: String) -> Res:
  match held:
    case True{}:
      +rec : M.Dep = M.Dep{M.dep.name(asked), hash, entry, M.Hub{nv}}
      dep.fit(Book.dep.answers(dir, asked, rec), M.dep.name(asked), rec, hub.says(nv, hash), [])
    case False{}:
      No{"ez: " ++ entry ++ " is not in " ++ nv}

def hub.body(right: Bool, +dir: String, +asked: M.Dep, +hash: String, +nv: String, +body: String) -> Res:
  match right:
    case True{}:
      +fs = L.manifest.files(String.lines(body))
      +own = M.dep.entry(asked)
      hub.held(Bool.or(String.is_empty(own), Ent.holds(fs, Path.norm(own))), dir, asked, hash, nv,
        Ent.pick(String.is_empty(own), Named.hub.part(nv), fs, own))
    case False{}:
      No{"ez: the hub's manifest for " ++ nv ++ " does not hash to " ++ hash}

def hub.served(got: Up.Heard, ask: Up.Ask, +dir: String, +asked: M.Dep, +hash: String, +nv: String) -> Res:
  match got:
    case Up.Open{}:
      Want{ask}
    case Up.Heard{answer}:
      match answer:
        case Up.HubSaid{Web.Have{+body}}:
          hub.body(String.eq(Up.hash.of(body), hash), dir, asked, hash, nv, body)
        case Up.HubSaid{Web.Miss{why}}:
          No{"ez: " ++ nv ++ " is " ++ hash ++ ", and the hub did not serve it (" ++ why ++ ")"}
        case Up.Miss{why}:
          No{why}
        case _:
          No{"ez: the hub was not answered with what it served"}

# the hash the hub gives a name, once it is a `0x` name
def hub.named(
  ok: Bool,
  +rs: List<&2, Up.Reply>,
  +dir: String,
  +hub: String,
  +asked: M.Dep,
  +hash: String,
  +nv: String
) -> Res:
  match ok:
    case True{}:
      +ask : Up.Ask = Up.HubHas{hub, hash}
      hub.served(Up.heard(rs, ask), ask, dir, asked, hash, nv)
    case False{}:
      No{"ez: the hub at " ++ hub ++ " names no package " ++ nv ++ " (it answered `" ++ hash ++ "`)"}

def hub.said(said: Up.Said, +rs: List<&2, Up.Reply>, +dir: String, +hub: String, +asked: M.Dep, +nv: String) -> Res:
  match said:
    case Up.Said{text}:
      +hash = String.trim(text)
      hub.named(L.hash.ok(hash), rs, dir, hub, asked, hash, nv)
    case Up.Unsaid{why}:
      No{"ez: the hub at " ++ hub ++ " has no package " ++ nv ++ " (" ++ why ++ ")"}
    case Up.Unasked{ask}:
      Want{ask}

# an ask for a hub package, by a name the hub rules in
def hub.one(ruled: Bool, +rs: List<&2, Up.Reply>, +dir: String, +hub: String, +asked: M.Dep, +nv: String) -> Res:
  match ruled:
    case True{}:
      hub.said(Up.text.said(rs, Up.HubName{hub, nv}), rs, dir, hub, asked, nv)
    case False{}:
      No{K.unnamed.why(nv)}

# a section that names no package: it has no hash, no name and no repo
def hub.none(none: Bool, +rs: List<&2, Up.Reply>, +dir: String, +hub: String, +asked: M.Dep, +nv: String) -> Res:
  match none:
    case True{}:
      No{"ez: " ++ label(M.dep.name(asked)) ++ " names no package: it has no hub, no git and no hash"}
    case False{}:
      hub.one(K.name.ok(nv), rs, dir, hub, asked, nv)

# the ref a git ask names: its commit when it gives one, and its tag otherwise
def ref(source: M.Source) -> String:
  +src = source
  +rev = M.source.rev(src)
  Bool.pick(String, String.is_empty(rev), M.source.tag(src), rev)

# every package one committed source imports by its hash. The trees under
# `.ez/` are packages, not the project's own sources.
def imported.one(+src: Up.Found) -> List<&2, String>:
  Up.Found{at, text} = src
  Bool.pick(List<&2, String>, String.starts_with(at, ".ez/"), [], L.specs(K.header(text)))

# every package the committed sources import by its hash
def imported(fs: List<&2, Up.Found>) -> List<&2, String>:
  match fs:
    case []:
      []
    case +h <> t:
      List.append(&2, String, imported.one(h), imported(t))

# a name the project imports, and otherwise what the rest gives. The rest
# arrives as a thunk, so the first hit ends the search.
def git.name.step(hit: Bool, name: String, rest: Unit -> String) -> String:
  match hit:
    case True{}:
      name
    case False{}:
      rest(Unit{})

# the first of a package's names the project imports, and otherwise the walk's
def git.name.go(names: List<&2, String>, +hash: String, +used: List<&2, String>) -> String:
  match names:
    case []:
      hash
    case +h <> t:
      git.name.step(L.seen.holds(used, h), h, _u => git.name.go(t, hash, used))

# the name a checkout's package takes: the walk's, the one without its README,
# or the one without its README and its LICENSE files, by which one the
# project imports
def git.name(+hash: String, +fs: List<&2, K.Item>, +used: List<&2, String>) -> String:
  +plain = K.readmeless(fs)
  git.name.go([hash, Up.hash.of(K.manifest.lines(plain)), Up.hash.of(K.manifest.lines(K.bare(plain)))], hash, used)

# the checkout a git ask resolved to: its repo and commit, the entry its
# package is walked from, and its NAR hash
type Tree is Data:
  Tree{url: String, rev: String, entry: String, nar: String}

# a git ask's record, once the project's imports are known. The tree is the
# whole checkout's, which the lock judges by the rule the name was taken by.
def git.known(
  srcs: Up.Srcs,
  +dir: String,
  +asked: M.Dep,
  +tree: Tree,
  +hash: String,
  +root: String,
  fs: List<&2, K.Source>,
  +sums: List<&2, K.Item>
) -> Res:
  match srcs:
    case Up.Srcs{found}:
      Tree{+url, +rev, +entry, +nar} = tree
      +name = git.name(hash, K.files_of(sums), imported(found))
      +src = M.source.dep(asked)
      +rec : M.Dep = M.Dep{M.dep.name(asked), name, entry, M.Git{url, rev, M.source.tag(src), root, nar, False{}}}
      dep.fit(Book.dep.answers(dir, asked, rec), M.dep.name(asked), rec,
        dep.says(asked, name, rev),
        [Up.Laid{name, nar, K.manifest_of(sums), K.texts(K.files_of(sums), fs)}])
    case Up.SrcsWait{ask}:
      Want{ask}
    case Up.SrcsNo{why}:
      No{why}

# a git ask's record, from the package its checkout holds
def git.walked(
  got: K.Walked,
  +rs: List<&2, Up.Reply>,
  +dir: String,
  +asked: M.Dep,
  +tree: Tree
) -> Res:
  match got:
    case K.Walked{+hash, +root, fs, +sums}:
      git.known(Up.sources(rs, Up.Committed{}), dir, asked, tree, hash, root, fs, sums)
    case K.Asks{at}:
      No{"ez: " ++ at ++ " was never read"}
    case K.Refused{why}:
      No{why}

def tree.entry(tree: Tree) -> String:
  Tree{_url, _rev, entry, _nar} = tree
  entry

# the entry has to be in the checkout for there to be a package to walk
def git.entry(
  got: Maybe<&2, String>,
  +rs: List<&2, Up.Reply>,
  +dir: String,
  +asked: M.Dep,
  +tree: Tree,
  +fs: List<&2, K.Source>
) -> Res:
  match got:
    case Some{_text}:
      git.walked(K.of.fuel(K.walk.fuel(fs), Path.norm(tree.entry(tree)), fs), rs, dir, asked, tree)
    case None{}:
      Tree{url, rev, entry, _nar} = tree
      No{"ez: " ++ entry ++ " is not in " ++ url ++ " at " ++ rev}

# the checkout, once it is known
def git.tree(
  got: Up.Heard,
  ask: Up.Ask,
  +rs: List<&2, Up.Reply>,
  +dir: String,
  +asked: M.Dep,
  +url: String,
  +rev: String
) -> Res:
  match got:
    case Up.Open{}:
      Want{ask}
    case Up.Heard{answer}:
      match answer:
        case Up.Cloned{+nar, +fs}:
          +own = M.dep.entry(asked)
          +entry = Bool.pick(String, String.is_empty(own), Git.entry.maybe(K.look(fs, "ez.toml")), own)
          git.entry(K.look(fs, Path.norm(entry)), rs, dir, asked, Tree{url, rev, entry, nar}, fs)
        case Up.Miss{why}:
          No{why}
        case _:
          No{"ez: a checkout was not answered with one"}

# the commit the ask's ref names, then the checkout at it
def git.tip(tip: Up.Tip, +rs: List<&2, Up.Reply>, +dir: String, +asked: M.Dep, +url: String) -> Res:
  match tip:
    case Up.At{+rev, _tag, _branch}:
      +ask : Up.Ask = Up.Clone{url, rev}
      git.tree(Up.heard(rs, ask), ask, rs, dir, asked, url, rev)
    case Up.TipWait{ask}:
      Want{ask}
    case Up.TipNo{why}:
      No{why}

# a git ask has to name a tag or a commit. One that names neither would lock
# whatever the remote points at that day, and ez.toml would not say so.
def git.one(none: Bool, +rs: List<&2, Up.Reply>, +dir: String, +asked: M.Dep, +url: String, +ref: String) -> Res:
  match none:
    case True{}:
      No{"ez: " ++ label(M.dep.name(asked)) ++ " names no tag and no rev; `ez add " ++ url ++ "` picks one"}
    case False{}:
      git.tip(Up.follow(rs, url, ref), rs, dir, asked, url)

# an open ask, by what it asks for. The source is named as the lock's
# directory reads it, which is how a lock records it.
def dep.src(source: M.Source, +rs: List<&2, Up.Reply>, +dir: String, +hub: String, +asked: M.Dep) -> Res:
  match source:
    case M.Hub{+nv}:
      hub.none(String.is_empty(nv), rs, dir, hub, asked, nv)
    case M.Git{+url, +rev, +tag, _root, _nar, _vend}:
      +want = Bool.pick(String, String.is_empty(rev), tag, rev)
      git.one(String.is_empty(want), rs, dir, asked, Path.anchor(dir, url), want)
    case M.Member{_path, _nv}:
      Idle{}

# one dependency, which holds a pin or is open
def dep.at(whole: Bool, +rs: List<&2, Up.Reply>, +dir: String, +hub: String, +asked: M.Dep) -> Res:
  match whole:
    case True{}:
      Idle{}
    case False{}:
      dep.src(M.source.dep(asked), rs, dir, hub, asked)

def dep.one(+dir: String, +hub: String, +asked: M.Dep, +rs: List<&2, Up.Reply>) -> Res:
  dep.at(Book.dep.whole(asked), rs, dir, hub, asked)

# ---------------------------------------------------------------------------
# one tool

# what was found for one tool, as `Res` is for a dependency
type Fill is Data:
  Kept{}
  Filled{pin: M.Source, says: List<&2, String>}
  FillWant{ask: Up.Ask}
  FillNo{why: String}

# a record, taken only when the tool reads with it
def tool.fit(fits: Bool, +name: String, pin: M.Source, says: List<&2, String>) -> Fill:
  match fits:
    case True{}:
      Filled{pin, says}
    case False{}:
      FillNo{"ez: tools." ++ name ++
        " gives a narHash its commit does not have, or a rev that is not a full commit"}

# the commit a tool's ref names, weighed
def tool.weighed(wd: Up.Wd, +dir: String, +asked: M.Cli, +url: String, +rev: String) -> Fill:
  match wd:
    case Up.Wd{+nar}:
      +src = M.tool.source(asked)
      +pin : M.Source = M.Git{url, rev, M.source.tag(src), M.root.or(M.source.root(src)), nar, False{}}
      tool.fit(Book.tool.reads(dir, src, pin), M.tool.name(asked), pin, tool.says(asked, rev))
    case Up.WdWait{ask}:
      FillWant{ask}
    case Up.WdNo{why}:
      FillNo{why}

def tool.tip(tip: Up.Tip, +rs: List<&2, Up.Reply>, +dir: String, +asked: M.Cli, +url: String) -> Fill:
  match tip:
    case Up.At{+rev, _tag, _branch}:
      tool.weighed(Up.weighed(rs, Up.Weigh{url, rev}), dir, asked, url, rev)
    case Up.TipWait{ask}:
      FillWant{ask}
    case Up.TipNo{why}:
      FillNo{why}

# one tool, which is open or is left
def tool.at(open: Bool, +rs: List<&2, Up.Reply>, +dir: String, +asked: M.Cli) -> Fill:
  match open:
    case False{}:
      Kept{}
    case True{}:
      +src = M.tool.source(asked)
      +url = Path.anchor(dir, M.source.url(src))
      tool.tip(Up.follow(rs, url, ref(src)), rs, dir, asked, url)

def tool.one(+dir: String, +asked: M.Cli, +rs: List<&2, Up.Reply>) -> Fill:
  tool.at(tool.open(M.tool.source(asked)), rs, dir, asked)

# ---------------------------------------------------------------------------
# every ask

# what was found: the records, what a person is told, the trees checked out,
# the questions still open, and the first refusal, "" for none
type Found is Data:
  Found{deps: List<&2, M.Dep>, tools: List<&2, M.Cli>, says: List<&2, String>, trees: List<&2, Up.Laid>,
    asks: List<&2, Up.Ask>, bad: String}

# a record under a section's name
def named(rec: M.Dep, name: String) -> M.Dep:
  M.Dep{_name, hash, entry, src} = rec
  M.Dep{name, hash, entry, src}

# one dependency in front of the rest, its record under the section's own
# name. A refusal ahead of the rest wins, so the first in ledger order is the
# one given.
def dep.put(res: Res, +name: String, rest: Found) -> Found:
  match res:
    case Idle{}:
      rest
    case Got{rec, says, trees}:
      Found{ds, ts, sy, tr, as, bad} = rest
      Found{named(rec, name) <> ds, ts, List.append(&2, String, says, sy),
        List.append(&2, Up.Laid, trees, tr), as, bad}
    case Want{ask}:
      Found{ds, ts, sy, tr, as, bad} = rest
      Found{ds, ts, sy, tr, ask <> as, bad}
    case No{why}:
      Found{ds, ts, sy, tr, as, _bad} = rest
      Found{ds, ts, sy, tr, as, Up.halt.why(why)}

# one tool in front of the rest, so
def tool.put(got: Fill, +name: String, rest: Found) -> Found:
  match got:
    case Kept{}:
      rest
    case Filled{pin, says}:
      Found{ds, ts, sy, tr, as, bad} = rest
      Found{ds, M.Cli{name, "", "", pin} <> ts, List.append(&2, String, says, sy), tr, as, bad}
    case FillWant{ask}:
      Found{ds, ts, sy, tr, as, bad} = rest
      Found{ds, ts, sy, tr, ask <> as, bad}
    case FillNo{why}:
      Found{ds, ts, sy, tr, as, _bad} = rest
      Found{ds, ts, sy, tr, as, Up.halt.why(why)}

# every tool, in the order ez.toml writes them
def tools.walk(ts: List<&2, M.Cli>, +dir: String, +rs: List<&2, Up.Reply>) -> Found:
  match ts:
    case []:
      Found{[], [], [], [], [], ""}
    case +hd <> tl:
      tool.put(tool.one(dir, hd, rs), M.tool.name(hd), tools.walk(tl, dir, rs))

# every dependency, and then every tool
def deps.walk(ds: List<&2, M.Dep>, +dir: String, +hub: String, +rs: List<&2, Up.Reply>, tools: Found) -> Found:
  match ds:
    case []:
      tools
    case +hd <> tl:
      dep.put(dep.one(dir, hub, hd, rs), M.dep.name(hd), deps.walk(tl, dir, hub, rs, tools))

# ---------------------------------------------------------------------------
# the ledger the lock is made from

# records just found, ahead of the pins a lock holds
def ahead(ds: List<&2, M.Dep>, ts: List<&2, M.Cli>, held: L.Pins) -> L.Pins:
  L.Pins{hds, hts} = held
  L.Pins{List.append(&2, M.Dep, ds, hds), List.append(&2, M.Cli, ts, hts)}

# ez.toml read with what was found ahead of what the lock held
def with(book: Book.Book, ds: List<&2, M.Dep>, ts: List<&2, M.Cli>) -> Book.Book:
  Book.Book{text, dir, held} = book
  Book.Book{text, dir, ahead(ds, ts, held)}

# the records found for dependencies, and those found for tools
def found.deps(found: Found) -> List<&2, M.Dep>:
  Found{ds, _ts, _says, _trees, _asks, _bad} = found
  ds

def found.tools(found: Found) -> List<&2, M.Cli>:
  Found{_ds, ts, _says, _trees, _asks, _bad} = found
  ts

# what a ledger's asks were resolved to
def found.of(asks: M.Read, +dir: String, +rs: List<&2, Up.Reply>) -> Found:
  match asks:
    case M.Bad{_why}:
      Found{[], [], [], [], [], ""}
    case M.Good{M.Manifest{_n, _e, _b, +hub, _pa, _pv, ds, ts}}:
      deps.walk(ds, dir, M.hub.or(hub), rs, tools.walk(ts, dir, rs))

def pins.at(shut: Bool, held: L.Pins, found: Unit -> Found) -> L.Pins:
  match shut:
    case True{}:
      held
    case False{}:
      +got = found(Unit{})
      ahead(found.deps(got), found.tools(got), held)

# the pins a command that edits a ledger reads it with (ws/opened.bend): the
# ones its lock holds, behind what the open asks were resolved to
def pins(+book: Book.Book, held: L.Pins, +rs: List<&2, Up.Reply>) -> L.Pins:
  +asks = Book.asked(book)
  pins.at(closed(asks), held, _u => found.of(asks, Book.dir(book), rs))

# every ask resolved: the ledger, with the trees checked out for it and what a
# person is told. ez.toml stays as it is, so nothing is written around the
# lock. A ledger that still has an open ask is no ledger to lock.
def ready(shut: Bool, +read: M.Read, says: List<&2, String>, trees: List<&2, Up.Laid>) -> Up.Next:
  match shut:
    case True{}:
      Up.Next{read, False{}, "", [], trees, [], says, [], [], [], []}
    case False{}:
      Up.stopped(read, "ez: a section of ez.toml does not read with what it resolved to", [])

# the questions still open: the lock waits for them. A command that locks and
# does not ask them ends on the reason instead.
def waits(
  asks: List<&2, Up.Ask>,
  +book: Book.Book,
  ds: List<&2, M.Dep>,
  ts: List<&2, M.Cli>,
  says: List<&2, String>,
  trees: List<&2, Up.Laid>
) -> Up.Next:
  match asks:
    case []:
      +full = with(book, ds, ts)
      ready(closed(Book.asked(full)), Book.read(full), says, trees)
    case hd <> tl:
      Up.stopped(Book.read(book), "ez: ez.toml asks for something ez.lock.toml does not hold; run `ez lock`", hd <> tl)

# a refusal wins over every question still open
def settled(none: Bool, +bad: String, found: Found, +book: Book.Book) -> Up.Next:
  match none:
    case True{}:
      Found{ds, ts, says, trees, asks, _bad} = found
      waits(asks, book, ds, ts, says, trees)
    case False{}:
      Up.stopped(Book.read(book), bad, [])

# the first refusal, "" for none
def found.bad(found: Found) -> String:
  Found{_ds, _ts, _says, _trees, _asks, bad} = found
  bad

# a ledger's open asks, resolved with the answers so far
def resolve(asks: M.Read, +book: Book.Book, +rs: List<&2, Up.Reply>) -> Up.Next:
  match asks:
    case M.Bad{_why}:
      Up.plain(Book.read(book))
    case M.Good{M.Manifest{_n, _e, _b, +hub, _pa, _pv, ds, ts}}:
      +found = deps.walk(ds, Book.dir(book), M.hub.or(hub), rs, tools.walk(ts, Book.dir(book), rs))
      settled(String.is_empty(found.bad(found)), found.bad(found), found, book)

def next.at(shut: Bool, asks: M.Read, +book: Book.Book, +rs: List<&2, Up.Reply>) -> Up.Next:
  match shut:
    case True{}:
      Up.plain(Book.read(book))
    case False{}:
      resolve(asks, book, rs)

# what a plain lock is made from: ez.toml with its pins, those the lock held
# and those the answers resolve. With nothing open it is ez.toml as it reads.
def next(+book: Book.Book, +rs: List<&2, Up.Reply>) -> Up.Next:
  +asks = Book.asked(book)
  next.at(closed(asks), asks, book, rs)
