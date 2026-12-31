# ws/shared: the dependencies a workspace shares
# (laws/WorkspaceSharesDependencies.bend). The root's `[workspace]` has one
# `[workspace.deps.<name>]` section for each (ws/workspace.bend), written as
# a `[deps.<name>]` section is, and a ledger of the workspace takes it with a
# `[deps.<name>]` section that says `workspace = true` and nothing else. Such
# a section is read as the shared entry written out from that ledger's own
# directory, with the pin the root's lock holds for it. So the joint ledger,
# and everything planned from it, is what it would be had every one of those
# sections been written out. The entry's relative path is read from the
# root, and written out so that the ledger's directory reads it the same.
# Everything here is pure.
import Base
import emerging-eztoml@0.11.0.0/main.bend as E
import ../ledger/manifest.bend as M
import ../ledger/render.bend as Rend
import ../lock/book.bend as Book
import ../lock/lock.bend as L
import ../lock/asks.bend as Asks
import ../pkg/path.bend as P

# whether the workspace shares a dependency of this name
def has(ds: List<&2, M.Dep>, +name: String) -> Bool:
  match ds:
    case []:
      False{}
    case +hd <> tl:
      rest = has(tl, name)
      Bool.or(String.eq(M.dep.name(hd), name), rest)

# the first of two reasons that says something, "" when neither does
def first(+here: String, +rest: String) -> String:
  Bool.pick(String, String.is_empty(here), rest, here)

# ---------------------------------------------------------------------------
# an entry with its pin

# a shared entry with the pin the lock records under its name
def fill.one(+entry: M.Dep, +recs: List<&2, M.Dep>) -> M.Dep:
  Book.dep.fill("", entry, M.find(recs, M.dep.name(entry)))

# every shared entry, so
def fill.all(ds: List<&2, M.Dep>, +recs: List<&2, M.Dep>) -> List<&2, M.Dep>:
  match ds:
    case []:
      []
    case hd <> tl:
      fill.one(hd, recs) <> fill.all(tl, recs)

# every shared entry with the pins of the root's lock
def fill(ds: List<&2, M.Dep>, pins: L.Pins) -> List<&2, M.Dep>:
  L.Pins{recs, _tools} = pins
  fill.all(ds, recs)

# the records of these whose name the workspace shares
def pins(recs: List<&2, M.Dep>, +shared: List<&2, M.Dep>) -> List<&2, M.Dep>:
  match recs:
    case []:
      []
    case +hd <> tl:
      +rest = pins(tl, shared)
      Bool.pick(List<&2, M.Dep>, has(shared, M.dep.name(hd)), hd <> rest, rest)

# a ledger with `recs` ahead of the dependency records it is read with
def ahead(recs: List<&2, M.Dep>, new: Book.Book) -> Book.Book:
  Book.Book{text, dir, held} = new
  L.Pins{ds, ts} = held
  Book.Book{text, dir, L.Pins{List.append(&2, M.Dep, recs, ds), ts}}

# the ledger a command leaves at the root, read with the pins `book`, the
# root's as it was, has for the shared entries too: no section of the root need
# take one, and an entry with no pin is an ask the lock cannot answer
def left.over(new: Book.Book, held: L.Pins, +shared: List<&2, M.Dep>) -> Book.Book:
  L.Pins{recs, _tools} = held
  ahead(pins(recs, shared), new)

def left.pinned(new: Book.Book, +book: Book.Book, +shared: List<&2, M.Dep>) -> Book.Book:
  left.over(new, Book.held(book), shared)

# ---------------------------------------------------------------------------
# a section written out

# an entry's source as the ledger in `dir` writes it: a relative path is read
# from the root, so it is written as the way back to it from there
def source.from(+dir: String, src: M.Source) -> M.Source:
  match src:
    case M.Hub{nv}:
      M.Hub{nv}
    case M.Git{url, rev, tag, root, nar, vend}:
      M.Git{P.back(dir, P.anchor("", url)), rev, tag, root, nar, vend}
    case M.Member{path, named}:
      M.Member{path, named}

# an entry as the section of this name in the ledger in `dir`
def from(+dir: String, +name: String, entry: M.Dep) -> M.Dep:
  M.Dep{_n, hash, file, src} = entry
  M.Dep{name, hash, file, source.from(dir, src)}

# whether a section says `workspace = true` and nothing else
def bare(dep: M.Dep) -> Bool:
  M.Dep{_name, +hash, +entry, src} = dep
  match src:
    case M.Hub{_nv}:
      False{}
    case M.Git{_url, _rev, _tag, _root, _nar, _vend}:
      False{}
    case M.Member{+path, +nv}:
      Bool.and(Bool.and(String.is_empty(hash), String.is_empty(entry)),
        Bool.and(String.is_empty(path), String.is_empty(nv)))

# whether a section is read from the workspace's shared entry: it says
# `workspace = true` alone, and the workspace shares its name
def takes(+shared: List<&2, M.Dep>, +dep: M.Dep) -> Bool:
  Bool.and(bare(dep), has(shared, M.dep.name(dep)))

# a section, once it is known whether it is read from a shared entry
def out.at(hit: Bool, +shared: List<&2, M.Dep>, +dir: String, +dep: M.Dep) -> M.Dep:
  match hit:
    case True{}:
      from(dir, M.dep.name(dep), M.find(shared, M.dep.name(dep)))
    case False{}:
      dep

# a section of the ledger in `dir` as it is read: a shared one written out,
# and any other as it is
def out.dep(+shared: List<&2, M.Dep>, +dir: String, +dep: M.Dep) -> M.Dep:
  out.at(takes(shared, dep), shared, dir, dep)

# every section of a ledger, so
def out.deps(+shared: List<&2, M.Dep>, +dir: String, ds: List<&2, M.Dep>) -> List<&2, M.Dep>:
  match ds:
    case []:
      []
    case hd <> tl:
      out.dep(shared, dir, hd) <> out.deps(shared, dir, tl)

# a ledger in `dir`, so
def out.manifest(+shared: List<&2, M.Dep>, +dir: String, mm: M.Manifest) -> M.Manifest:
  M.Manifest{name, entry, bin, hub, pubas, pubver, ds, ts} = mm
  M.Manifest{name, entry, bin, hub, pubas, pubver, out.deps(shared, dir, ds), ts}

# ---------------------------------------------------------------------------
# what a shared entry may hold

# what an entry is pinned at, as a person reads it: a hub package's
# `<name>@<version>` or its hash, or a repo with its tag or commit, with the
# file named and `vendored` when the section says so
def version(dep: M.Dep) -> String:
  M.Dep{_name, +hash, +entry, src} = dep
  match src:
    case M.Hub{+nv}:
      Bool.pick(String, String.is_empty(nv), hash, nv)
    case M.Git{url, rev, +tag, _root, _nar, vend}:
      url ++ " at " ++ Bool.pick(String, String.is_empty(tag), rev, tag) ++
        Bool.pick(String, String.is_empty(entry), "", " (" ++ entry ++ ")") ++
        Bool.pick(String, vend, " (vendored)", "")
    case M.Member{_path, _nv}:
      "a workspace member"

# why an entry cannot be shared, once its source is known: it says
# `workspace = true`, or names no hub package and no repo, or holds what no
# ledger can be written with
def bad.of(src: M.Source, +head: String, +hash: String, +entry: String) -> String:
  match src:
    case M.Member{_path, _nv}:
      head ++ "says workspace = true; a shared dependency names its hub package or its git repository"
    case M.Hub{+nv}:
      Bool.pick(String, Bool.and(String.is_empty(nv), String.is_empty(hash)),
        head ++ "names no hub package and no git repository",
        Bool.pick(String, Bool.and(Rend.clean(nv), Bool.and(Rend.clean(hash), Rend.clean(entry))), "",
          head ++ "holds a quote, a backslash or a control character"))
    case M.Git{url, rev, tag, root, nar, vend}:
      Bool.pick(String, Bool.and(Rend.source.ok(M.Git{url, rev, tag, M.root.or(root), nar, vend}), Rend.clean(entry)),
        "", head ++ "holds a quote, a backslash or a control character")

# a name that is no bare key cannot head a table ez writes; any other entry
# is judged by what it holds
def bad.name(bare: Bool, +name: String, src: M.Source, +hash: String, +entry: String) -> String:
  match bare:
    case True{}:
      bad.of(src, "ez: [workspace.deps." ++ name ++ "] in ez.toml ", hash, entry)
    case False{}:
      "ez: [workspace.deps] in ez.toml shares \"" ++ name ++ "\"; a shared name is letters, digits, - and _"

# the same of an entry
def bad.src(dep: M.Dep) -> String:
  M.Dep{+name, hash, entry, src} = dep
  bad.name(E.bare(name), name, src, hash, entry)

# why the first entry that cannot be shared cannot, "" when each can
def bad(ds: List<&2, M.Dep>) -> String:
  match ds:
    case []:
      ""
    case +hd <> tl:
      first(bad.src(hd), bad(tl))

# ---------------------------------------------------------------------------
# the entries an edit of the workspace leaves

# an entry as ez.toml is to hold it after a command: as it was written when
# the command left it as it was, and otherwise as what was asked for
def ask.after(same: Bool, +was: List<&2, M.Dep>, ask: M.Dep, after: M.Dep) -> M.Dep:
  match same:
    case True{}:
      ask
    case False{}:
      Asks.dep.ask(was, after)

# the `[workspace.deps.<name>]` section of an entry
def text.one(dependency: M.Dep) -> String:
  M.Dep{n, h, e, s} = dependency
  "\n[workspace.deps." ++ n ++ "]\n" ++ Rend.line("hash", h) ++ Rend.source(s) ++ Rend.line("entry", e)

# every section
def text.all(ds: List<&2, M.Dep>) -> String:
  match ds:
    case []:
      ""
    case hd <> tl:
      text.one(hd) ++ text.all(tl)

# the shared table as ez.toml writes it, nothing when the workspace shares
# nothing
def text(ds: List<&2, M.Dep>) -> String:
  match ds:
    case []:
      ""
    case hd <> tl:
      "\n[workspace.deps]\n" ++ text.all(hd <> tl)
