# add/rekeyed: the lines an add says when it puts another package under a key
# that is taken, as `--rename` onto a key does (laws/ReplacedKeyIsSaid.bend).
# Another package is another hub name, or another repository or folder of one:
# another version or commit of the same one says nothing. A workspace root's
# shared entry that changes is said once, with the ledgers that take it. It is
# pure: add/run.bend reads the ledgers as they were and adds the lines to the
# plan.
import Base
import ../ledger/manifest.bend as M
import ../lock/book.bend as Book
import ../lock/plan.bend as P
import ../pkg/path.bend as Path
import ../tool/named.bend as N
import ../ws/folded.bend as Fold
import ../ws/joint.bend as J
import ../ws/relock.bend as Rel
import ../ws/shared.bend as Sh
import ../ws/workspace.bend as W

def same.hub(+nv: String, now: M.Source) -> Bool:
  match now:
    case M.Hub{other}:
      String.eq(N.name.of(nv), N.name.of(other))
    case M.Git{_url, _rev, _tag, _root, _nar, _vend}:
      False{}
    case M.Member{_path, _named}:
      False{}

def same.git(url: String, root: String, now: M.Source) -> Bool:
  match now:
    case M.Hub{_nv}:
      False{}
    case M.Git{other, _rev, _tag, folder, _nar, _vend}:
      Bool.and(String.eq(url, other), String.eq(M.root.or(root), M.root.or(folder)))
    case M.Member{_path, _named}:
      False{}

def same.member(now: M.Source) -> Bool:
  match now:
    case M.Hub{_nv}:
      False{}
    case M.Git{_url, _rev, _tag, _root, _nar, _vend}:
      False{}
    case M.Member{_path, _named}:
      True{}

# whether two sources are of one package. A hub name is what stands before the
# `@` of `<name>@<version>`, and a git package is a repository and a folder of
# it, whatever the commit.
def same(was: M.Source, now: M.Source) -> Bool:
  match was:
    case M.Hub{a}:
      same.hub(a, now)
    case M.Git{url, _rev, _tag, root, _nar, _vend}:
      same.git(url, root, now)
    case M.Member{_path, _named}:
      same.member(now)

# a git package's folder, said when it is not the top
def folder(top: Bool, root: String) -> String:
  match top:
    case True{}:
      ""
    case False{}:
      " folder " ++ root

# a source as a line names it
def shown(source: M.Source) -> String:
  match source:
    case M.Hub{nv}:
      nv
    case M.Git{url, _rev, _tag, root, _nar, _vend}:
      +dir = M.root.or(root)
      url ++ folder(String.eq(dir, "."), dir)
    case M.Member{_path, _named}:
      "the workspace member"

# the line of one key of one file, unless its package stayed, or `covered` says
# another line has told of it
def line(+file: String, +key: String, +was: M.Source, +now: M.Source, covered: Bool) -> List<&2, String>:
  Bool.pick(List<&2, String>, Bool.or(covered, same(was, now)), [],
    [file ++ ": " ++ key ++ " was " ++ shown(was) ++ ", now " ++ shown(now)])

# whether a section is `workspace = true`
def bare(source: M.Source) -> Bool:
  match source:
    case M.Hub{_nv}:
      False{}
    case M.Git{_url, _rev, _tag, _root, _nar, _vend}:
      False{}
    case M.Member{_path, _named}:
      True{}

# the source the workspace shares under a key
def shared(sh: List<&2, M.Dep>, +key: String) -> M.Source:
  M.source.dep(M.find(sh, key))

# whether a section takes the workspace's entry
def takes(sh: List<&2, M.Dep>, +key: String, source: M.Source) -> Bool:
  Bool.and(bare(source), Sh.has(sh, key))

# what a section stands for: the shared entry it takes, or its own source
def resolved(took: Bool, sh: List<&2, M.Dep>, +key: String, source: M.Source) -> M.Source:
  match took:
    case True{}:
      shared(sh, key)
    case False{}:
      source

# whether a section moved as the shared entry did, `before` and `after` what it
# stood for: the entry's line tells of it then, and its ledger takes the entry
def followed(
  +wsh: List<&2, M.Dep>,
  +nsh: List<&2, M.Dep>,
  +key: String,
  before: M.Source,
  after: M.Source
) -> Bool:
  +old = shared(wsh, key)
  +new = shared(nsh, key)
  Bool.and(Bool.and(Sh.has(wsh, key), Sh.has(nsh, key)),
    Bool.and(Bool.not(same(old, new)), Bool.and(same(before, old), same(after, new))))

# the line of a section there was, `was` what it was, unless the entry's line
# tells of it
def section.was(
  +file: String,
  +key: String,
  +wsh: List<&2, M.Dep>,
  +nsh: List<&2, M.Dep>,
  +was: M.Source,
  +now: M.Source
) -> List<&2, String>:
  +before = resolved(takes(wsh, key, was), wsh, key, was)
  +after = resolved(takes(nsh, key, now), nsh, key, now)
  line(file, key, before, after, followed(wsh, nsh, key, before, after))

# the line of a key, when there was a section of it
def section.at(
  there: Bool,
  +file: String,
  +key: String,
  +wsh: List<&2, M.Dep>,
  +nsh: List<&2, M.Dep>,
  was: M.Source,
  now: M.Source
) -> List<&2, String>:
  match there:
    case True{}:
      section.was(file, key, wsh, nsh, was, now)
    case False{}:
      []

# the line of one section of a file as the plan leaves it
def section(
  +file: String,
  +wsh: List<&2, M.Dep>,
  +nsh: List<&2, M.Dep>,
  +was: List<&2, M.Dep>,
  dep: M.Dep
) -> List<&2, String>:
  M.Dep{+key, _hash, _entry, source} = dep
  section.at(Sh.has(was, key), file, key, wsh, nsh, M.source.dep(M.find(was, key)), source)

# the lines of a file's sections
def sections(
  +file: String,
  +wsh: List<&2, M.Dep>,
  +nsh: List<&2, M.Dep>,
  +was: List<&2, M.Dep>,
  now: List<&2, M.Dep>
) -> List<&2, String>:
  match now:
    case []:
      []
    case hd <> tl:
      List.append(&2, String, section(file, wsh, nsh, was, hd), sections(file, wsh, nsh, was, tl))

# one ledger of the workspace, or the only one: its directory from the root,
# and its text before the plan and after
type Led is Data:
  Led{dir: String, was: String, now: String}

# the sections a text declares, read from its directory
def deps.read(rd: M.Read, +dir: String) -> List<&2, M.Dep>:
  match rd:
    case M.Bad{_why}:
      []
    case M.Good{mm}:
      J.deps.at(dir, J.deps.of(mm))

# the sections of a ledger's text
def deps(+dir: String, +text: String) -> List<&2, M.Dep>:
  deps.read(M.parse(text), dir)

# a ledger as a line names it
def taker(root: Bool, +dir: String) -> String:
  match root:
    case True{}:
      "the root"
    case False{}:
      dir

# the ledger's name in front, when its section of the key takes the entry
def takers.put(hit: Bool, name: String, rest: List<&2, String>) -> List<&2, String>:
  match hit:
    case True{}:
      name <> rest
    case False{}:
      rest

# whether a ledger's section followed the entry there was of its key
def took(
  there: Bool,
  +wsh: List<&2, M.Dep>,
  +nsh: List<&2, M.Dep>,
  +key: String,
  +was: M.Source,
  +now: M.Source
) -> Bool:
  match there:
    case True{}:
      followed(wsh, nsh, key, resolved(takes(wsh, key, was), wsh, key, was),
        resolved(takes(nsh, key, now), nsh, key, now))
    case False{}:
      False{}

# whether a ledger takes the shared entry of a key: by `workspace = true`, or
# by a section of its own that moved with it
def taking(
  led: Led,
  +wsh: List<&2, M.Dep>,
  +nsh: List<&2, M.Dep>,
  +key: String
) -> Bool:
  match led:
    case Led{+dir, was, now}:
      +old = deps(dir, was)
      +ds = deps(dir, now)
      +src = M.source.dep(M.find(ds, key))
      Bool.and(Sh.has(ds, key),
        Bool.or(bare(src), took(Sh.has(old, key), wsh, nsh, key, M.source.dep(M.find(old, key)), src)))

# the ledgers whose section of a key takes the shared entry
def takers(ls: List<&2, Led>, +wsh: List<&2, M.Dep>, +nsh: List<&2, M.Dep>, +key: String) -> List<&2, String>:
  match ls:
    case []:
      []
    case +hd <> tl:
      Led{+dir, _was, _now} = hd
      takers.put(taking(hd, wsh, nsh, key), taker(String.is_empty(dir), dir), takers(tl, wsh, nsh, key))

# who takes it, when anyone does
def from(+names: List<&2, String>) -> String:
  Bool.pick(String, List.is_empty(&2, String, names), "",
    "; taken from there by " ++ String.join(names, ", "))

# the line of a shared entry that is another package's now
def entry.line(same: Bool, key: String, was: M.Source, now: M.Source, taken: String) -> List<&2, String>:
  match same:
    case True{}:
      []
    case False{}:
      ["ez.toml: the workspace's " ++ key ++ " was " ++ shown(was) ++ ", now " ++ shown(now) ++ taken]

# the line of one shared entry, when there was one of its key
def entry.at(
  there: Bool,
  +key: String,
  +was: M.Source,
  +now: M.Source,
  taken: String
) -> List<&2, String>:
  match there:
    case True{}:
      entry.line(same(was, now), key, was, now, taken)
    case False{}:
      []

# the lines of the shared entries
def entries(
  +wsh: List<&2, M.Dep>,
  +nsh: List<&2, M.Dep>,
  rest: List<&2, M.Dep>,
  +ls: List<&2, Led>
) -> List<&2, String>:
  match rest:
    case []:
      []
    case M.Dep{+key, _hash, _entry, source} <> tl:
      List.append(&2, String,
        entry.at(Sh.has(wsh, key), key, shared(wsh, key), source, from(takers(ls, wsh, nsh, key))),
        entries(wsh, nsh, tl, ls))

# the lines of every ledger's sections
def ledgers(ls: List<&2, Led>, +wsh: List<&2, M.Dep>, +nsh: List<&2, M.Dep>) -> List<&2, String>:
  match ls:
    case []:
      []
    case Led{+dir, was, now} <> tl:
      List.append(&2, String, sections(Path.join(dir, "ez.toml"), wsh, nsh, deps(dir, was), deps(dir, now)),
        ledgers(tl, wsh, nsh))

# every line, the root's ledger first among `ls`
def lines(+ls: List<&2, Led>) -> List<&2, String>:
  match ls:
    case []:
      []
    case Led{_dir, +was, +now} <> _tl:
      +wsh = J.deps.at("", W.shared.of(was))
      +nsh = J.deps.at("", W.shared.of(now))
      List.append(&2, String, entries(wsh, nsh, nsh, ls), ledgers(ls, wsh, nsh))

# the lines as things to say
def says(ls: List<&2, String>) -> List<&2, P.Effect>:
  match ls:
    case []:
      []
    case hd <> tl:
      P.Say{hd} <> says(tl)

# the plan with them said last; one that refuses changed nothing
def told(pl: P.Plan, lines: List<&2, String>) -> P.Plan:
  P.Plan{es, outcome} = pl
  match outcome:
    case P.Success{}:
      P.Plan{List.append(&2, P.Effect, es, says(lines)), P.Success{}}
    case P.Refused{why}:
      P.Plan{es, P.Refused{why}}

# ---------------------------------------------------------------------------
# the ledgers as they were and as the plan leaves them

# each ledger of a workspace beside what the plan writes there, its own text
# when the plan writes nothing
def seen(bs: List<&2, Fold.Both>) -> List<&2, Led>:
  match bs:
    case []:
      []
    case Fold.Both{dir, +book, wr} <> tl:
      Led{dir, Book.text(book), Fold.written.or(wr, Book.text(book))} <> seen(tl)

# the ledgers of a workspace, the root's first, by its `[workspace]` table
def spec.leds(
  rd: W.Read,
  book: Book.Book,
  fs: List<&2, J.Found>,
  run: Fold.Run,
  es: List<&2, P.Effect>
) -> List<&2, Led>:
  match rd:
    case W.Lone{}:
      []
    case W.Bad{_why}:
      []
    case W.Root{spec}:
      seen(Fold.both(run, Fold.leds(spec, book, fs), es))

# those of a workspace that was read
def rooted.leds(root: Rel.Rooted, es: List<&2, P.Effect>) -> List<&2, Led>:
  Rel.Rooted{at, rel, +book, fs, _listing, _lock} = root
  spec.leds(W.spec.of(Book.text(book)), book, fs, Fold.Run{at, W.segs.text(rel)}, es)

# the ledgers an add run in `ws` can change, `own` the text of the ez.toml
# where it runs, which a workspace has read already, and `es` its plan's effects
def leds(ws: Rel.Ws, +own: String, +es: List<&2, P.Effect>) -> List<&2, Led>:
  match ws:
    case Rel.Own{}:
      [Led{"", own, Fold.written.or(Fold.wrote(es, "ez.toml", "ez.toml", Fold.Wrote{False{}, ""}), own)}]
    case Rel.Inside{root}:
      rooted.leds(root, es)

# the plan of an add run in `ws`, with what it put under a taken key said
def rekeyed(ws: Rel.Ws, own: String, pl: P.Plan) -> P.Plan:
  P.Plan{+es, +outcome} = pl
  told(P.Plan{es, outcome}, lines(leds(ws, own, es)))
