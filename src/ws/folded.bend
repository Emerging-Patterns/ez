# ws/folded: a command that edits ledgers, in a workspace that shares
# dependencies (laws/WorkspaceSharedMoves.bend). The command is planned over
# the workspace written out (ws/shared.bend): every ledger as it would be had
# each section that says `workspace = true` for a shared dependency written
# the shared entry there, and the root with no shared table. That is a
# workspace like any other, and the command's own planner runs on it. Then
# the plan's writes of ledgers are folded back: the shared entry takes what
# the ledgers that took it now record, a section that took it and still
# records it says `workspace = true` again, and a ledger left as it was is
# not written. A plan that would leave a ledger asking for another version
# than the shared one is refused. Everything here is pure.
import Base
import ../ez/named.bend as Named
import ../ledger/manifest.bend as M
import ../ledger/render.bend as Rend
import ./up.bend as Up
import ../lock/plan.bend as LP
import ../lock/book.bend as Book
import ../lock/asks.bend as Asks
import ../pkg/path.bend as Path
import ../add/world.bend as A
import ../add/relock.bend as AR
import ./workspace.bend as W
import ./joint.bend as J
import ./shared.bend as Sh
import ./spread.bend as Sp
import ./relock.bend as Rel

# ---------------------------------------------------------------------------
# the ledgers of a workspace

# one of them: its directory from the root, "" for the root's, and the ledger
# as it is
type Led is Data:
  Led{dir: String, book: Book.Book}

# a listed ez.toml in front of the rest, once it is known whether it is a
# member's
def led.put(member: Bool, +dir: String, +book: Book.Book, rest: List<&2, Led>) -> List<&2, Led>:
  match member:
    case True{}:
      Led{dir, book} <> rest
    case False{}:
      rest

# a listed ez.toml in front of the rest, by the ledger it is
def led.at(
  lg: Maybe<&2, W.Ledger>,
  +dirs: List<&2, List<&2, String>>,
  +book: Book.Book,
  rest: List<&2, Led>
) -> List<&2, Led>:
  match lg:
    case None{}:
      rest
    case Some{+ll}:
      led.put(W.has(dirs, W.ledger.dir(ll)), W.segs.text(W.ledger.dir(ll)), book, rest)

# the members' ledgers among the listed ones
def leds.members(fs: List<&2, J.Found>, +dirs: List<&2, List<&2, String>>) -> List<&2, Led>:
  match fs:
    case []:
      []
    case J.Found{at, +book} <> tl:
      rest = leds.members(tl, dirs)
      led.at(W.ledger.of(at, Book.text(book)), dirs, book, rest)

# every ledger of a workspace, the root's first
def leds(spec: W.Spec, +book: Book.Book, +fs: List<&2, J.Found>) -> List<&2, Led>:
  Led{"", book} <> leds.members(fs, Sp.dirs(spec, book, fs))

# a ledger's path, from the root
def led.path(+dir: String) -> String:
  Path.join(dir, "ez.toml")

# ---------------------------------------------------------------------------
# the workspace written out

# a `[workspace]` table that shares nothing
def spec.bare(spec: W.Spec) -> W.Spec:
  W.Spec{es, ex, _sh} = spec
  W.Spec{es, ex, []}

# a ledger with another text
def book.text(book: Book.Book, +text: String) -> Book.Book:
  Book.Book{_was, dir, held} = book
  Book.Book{text, dir, held}

# a member's ledger written out, once it is known whether it takes anything
def plain.put(same: Bool, +book: Book.Book, +text: String) -> Book.Book:
  match same:
    case True{}:
      book
    case False{}:
      book.text(book, text)

# a member's ledger written out, once read
def plain.read(rd: M.Read, +shared: List<&2, M.Dep>, +dir: String, +book: Book.Book) -> Book.Book:
  match rd:
    case M.Bad{_why}:
      book
    case M.Good{+mm}:
      +next = Sh.out.manifest(shared, dir, mm)
      plain.put(String.eq(Rend.show(next), Rend.show(mm)), book, Rend.show(next))

# the ledger in `dir` written out
def plain.member(+shared: List<&2, M.Dep>, +dir: String, +book: Book.Book) -> Book.Book:
  plain.read(M.parse(Book.text(book)), shared, dir, book)

# the root's ledger written out, once read, with no shared table
def plain.root.read(rd: M.Read, +shared: List<&2, M.Dep>, +spec: W.Spec, +book: Book.Book) -> Book.Book:
  match rd:
    case M.Bad{_why}:
      book
    case M.Good{mm}:
      book.text(book, Up.root.text(Sh.out.manifest(shared, "", mm), spec, W.root.of(Book.text(book))))

# the root's ledger written out, by its `[workspace]` table
def plain.root.spec(rd: W.Read, +book: Book.Book) -> Book.Book:
  match rd:
    case W.Lone{}:
      book
    case W.Bad{_why}:
      book
    case W.Root{+spec}:
      plain.root.read(M.parse(Book.text(book)), W.shared.of(Book.text(book)), spec.bare(spec), book)

# the root's ledger written out
def plain.root(+book: Book.Book) -> Book.Book:
  plain.root.spec(W.spec.of(Book.text(book)), book)

# a ledger written out when it is a member's
def plain.if(member: Bool, +shared: List<&2, M.Dep>, +dir: String, +book: Book.Book) -> Book.Book:
  match member:
    case True{}:
      plain.member(shared, dir, book)
    case False{}:
      book

# a listed ez.toml written out, by the ledger it is
def plain.at(
  lg: Maybe<&2, W.Ledger>,
  +shared: List<&2, M.Dep>,
  +dirs: List<&2, List<&2, String>>,
  +book: Book.Book
) -> Book.Book:
  match lg:
    case None{}:
      book
    case Some{+ll}:
      plain.if(W.has(dirs, W.ledger.dir(ll)), shared, W.segs.text(W.ledger.dir(ll)), book)

# every listed ez.toml, so
def plain.found(
  fs: List<&2, J.Found>,
  +shared: List<&2, M.Dep>,
  +dirs: List<&2, List<&2, String>>
) -> List<&2, J.Found>:
  match fs:
    case []:
      []
    case J.Found{+at, +book} <> tl:
      rest = plain.found(tl, shared, dirs)
      J.Found{at, plain.at(W.ledger.of(at, Book.text(book)), shared, dirs, book)} <> rest

# the members' directories of the workspace at `book`
def dirs.read(rd: W.Read, +book: Book.Book, +fs: List<&2, J.Found>) -> List<&2, List<&2, String>>:
  match rd:
    case W.Lone{}:
      []
    case W.Bad{_why}:
      []
    case W.Root{+spec}:
      Sp.dirs(spec, book, fs)

# whether the workspace at a root shares nothing
def none(root: Rel.Rooted) -> Bool:
  Rel.Rooted{_at, _rel, book, _fs, _listing, _lock} = root
  List.is_empty(&2, M.Dep, W.shared.of(Book.text(book)))

# what is read of the root, written out, once it is known whether the
# workspace shares anything
def plain.rooted(none: Bool, root: Rel.Rooted) -> Rel.Rooted:
  match none:
    case True{}:
      root
    case False{}:
      Rel.Rooted{at, rel, +book, +fs, listing, lock} = root
      +dirs = dirs.read(W.spec.of(Book.text(book)), book, fs)
      Rel.Rooted{at, rel, plain.root(book), plain.found(fs, W.shared.of(Book.text(book)), dirs), listing, lock}

# where a command runs, written out
def plain(ws: Rel.Ws) -> Rel.Ws:
  match ws:
    case Rel.Own{}:
      Rel.Own{}
    case Rel.Inside{+root}:
      Rel.Inside{plain.rooted(none(root), root)}

# the ledger where a command runs, `rel` from the root, written out
def plain.here(+rel: List<&2, String>, +shared: List<&2, M.Dep>, +book: Book.Book) -> Book.Book:
  match rel:
    case []:
      plain.root(book)
    case hd <> tl:
      plain.member(shared, W.segs.text(hd <> tl), book)

# the ledger a command read, written out, when it read one
def plain.ledger(
  led: Maybe<&2, Book.Book>,
  +rel: List<&2, String>,
  +shared: List<&2, M.Dep>
) -> Maybe<&2, Book.Book>:
  match led:
    case None{}:
      None{}
    case Some{book}:
      Some{plain.here(rel, shared, book)}

# the ledger a command read in a workspace, written out when the workspace
# shares anything
def seen.root(none: Bool, root: Rel.Rooted, led: Maybe<&2, Book.Book>) -> Maybe<&2, Book.Book>:
  match none:
    case True{}:
      led
    case False{}:
      Rel.Rooted{_at, rel, book, _fs, _listing, _lock} = root
      plain.ledger(led, rel, W.shared.of(Book.text(book)))

# the ledger a command read where `ws` says it runs, written out
def seen(ws: Rel.Ws, led: Maybe<&2, Book.Book>) -> Maybe<&2, Book.Book>:
  match ws:
    case Rel.Own{}:
      led
    case Rel.Inside{+root}:
      seen.root(none(root), root, led)

# the World `ez add` reads, its ledger written out
def seen.add(ws: Rel.Ws, aw: A.World) -> A.World:
  A.World{args, here, home, ledger, ignore, replies, hubs} = aw
  A.World{args, here, home, seen(ws, ledger), ignore, replies, hubs}

# ---------------------------------------------------------------------------
# what a plan writes

# where the command runs: the way to the root, and the directory it is in,
# from the root
type Run is Data:
  Run{at: String, rel: String}

# the text the last write of `a` or of `b` among the effects puts there, "" and
# the flag down when there is none
type Wrote is Data:
  Wrote{put: Bool, text: String}

# the path a plan writes a ledger at, from where it runs
def seat(+run: Run, +dir: String) -> String:
  Run{at, _rel} = run
  Path.join(at, led.path(dir))

# whether a ledger is the one where the command runs
def here(+run: Run, +dir: String) -> Bool:
  Run{_at, rel} = run
  String.eq(rel, dir)

# the other path the plan may write a ledger at: `ez.toml` for its own
def seat.own(own: Bool, +path: String) -> String:
  match own:
    case True{}:
      "ez.toml"
    case False{}:
      path

# whether an effect's path is the one a folded ledger is written at
def hit(+run: Run, +dir: String, +path: String) -> Bool:
  Bool.or(String.eq(path, seat(run, dir)), String.eq(path, seat.own(here(run, dir), seat(run, dir))))

def wrote.pick(hit: Bool, +text: String, rest: Wrote) -> Wrote:
  match hit:
    case True{}:
      Wrote{True{}, text}
    case False{}:
      rest

def wrote.effect(effect: LP.Effect, +a: String, +b: String, was: Wrote) -> Wrote:
  match effect:
    case LP.Write{+path, text}:
      wrote.pick(Bool.or(String.eq(path, a), String.eq(path, b)), text, was)
    case LP.Lay{_pl, _hash, _files}:
      was
    case LP.Drop{_hash}:
      was
    case LP.Say{_text}:
      was
    case LP.Name{_nv, _hash}:
      was

# the last write of `a` or `b` among all the effects
def wrote(es: List<&2, LP.Effect>, +a: String, +b: String, was: Wrote) -> Wrote:
  match es:
    case []:
      was
    case hd <> tl:
      wrote(tl, a, b, wrote.effect(hd, a, b, was))

# a ledger: its directory, the ledger as it is, and what the plan puts there
type Both is Data:
  Both{dir: String, book: Book.Book, wrote: Wrote}

def both.one(+run: Run, led: Led, +es: List<&2, LP.Effect>) -> Both:
  Led{+dir, book} = led
  +path = seat(run, dir)
  Both{dir, book, wrote(es, path, seat.own(here(run, dir), path), Wrote{False{}, ""})}

# every ledger beside what the plan puts there
def both(+run: Run, ls: List<&2, Led>, +es: List<&2, LP.Effect>) -> List<&2, Both>:
  match ls:
    case []:
      []
    case hd <> tl:
      both.one(run, hd, es) <> both(run, tl, es)

# the dependencies of a ledger's text, none when it does not parse
def deps.read(rd: M.Read) -> List<&2, M.Dep>:
  match rd:
    case M.Bad{_why}:
      []
    case M.Good{mm}:
      J.deps.of(mm)

# the dependencies a text declares
def deps(+text: String) -> List<&2, M.Dep>:
  deps.read(M.parse(text))

# ---------------------------------------------------------------------------
# the shared entry after the plan

# a declaration as ez writes it, which is what was asked for
def declared(+dep: M.Dep) -> M.Dep:
  Asks.dep.ask([dep], dep)

# whether two declarations, as the root reads them, ask for one thing
def same.decl(a: M.Dep, b: M.Dep) -> Bool:
  J.dep.eq(declared(a), declared(b))

# whether two entries, as the root reads them, ask for different things
def differs(a: M.Dep, b: M.Dep) -> Bool:
  Bool.not(same.decl(a, b))

# whether two entries are of one package
def same.src(a: M.Source, b: M.Source) -> Bool:
  match a b:
    case M.Hub{an} M.Hub{bn}:
      String.eq(Named.hub.part(an), Named.hub.part(bn))
    case M.Git{au, _ar, _at, _ao, _an, _av} M.Git{bu, _br, _bt, _bo, _bn, _bv}:
      String.eq(au, bu)
    case _ _:
      False{}

# whether a section the plan left says what a shared entry is to take: it is
# of another version than the entry, and it was one that took the entry, or
# it is the command's own ledger's and of the same package
def says(+took: Bool, +own: Bool, +now: M.Dep, +entry: M.Dep) -> Bool:
  Bool.and(differs(now, entry),
    Bool.or(took, Bool.and(own, same.src(M.source.dep(now), M.source.dep(entry)))))

# the section of this key in a ledger the plan wrote, as the root reads it,
# when it says what the entry is to take
def moved.in(
  wr: Wrote,
  +dir: String,
  +took: Bool,
  +own: Bool,
  +entry: M.Dep,
  +rest: List<&2, M.Dep>
) -> List<&2, M.Dep>:
  match wr:
    case Wrote{put, text}:
      +ds = deps(text)
      +now = J.dep.at(dir, M.find(ds, M.dep.name(entry)))
      Bool.pick(List<&2, M.Dep>,
        Bool.and(Bool.and(put, Sh.has(ds, M.dep.name(entry))), says(took, own, now, entry)),
        now <> rest, rest)

# a ledger's section, once it is known whether it is one of those looked at
def moved.if(
  hit: Bool,
  wr: Wrote,
  +dir: String,
  +took: Bool,
  +own: Bool,
  +entry: M.Dep,
  rest: List<&2, M.Dep>
) -> List<&2, M.Dep>:
  match hit:
    case True{}:
      moved.in(wr, dir, took, own, entry, rest)
    case False{}:
      rest

# every such section, the command's own ledger's first when `own` holds, and
# every other's when it does not
def moved.all(
  bs: List<&2, Both>,
  +run: Run,
  +own: Bool,
  +entry: M.Dep
) -> List<&2, M.Dep>:
  match bs:
    case []:
      []
    case Both{+dir, book, wr} <> tl:
      +mine = here(run, dir)
      rest = moved.all(tl, run, own, entry)
      moved.if(Bool.not(Bool.xor(mine, own)), wr, dir, J.takes(deps(Book.text(book)), M.dep.name(entry)), mine,
        entry, rest)

def take.url(was: M.Source, +url: String) -> String:
  match was:
    case M.Hub{_nv}:
      url
    case M.Member{_path, _nv}:
      url
    case M.Git{+old, _rev, _tag, _root, _nar, _vend}:
      Bool.pick(String, String.eq(Path.anchor("", old), url), old, url)

def take.src(was: M.Source, now: M.Source) -> M.Source:
  match now:
    case M.Hub{nv}:
      M.Hub{nv}
    case M.Member{path, nv}:
      M.Member{path, nv}
    case M.Git{+url, rev, tag, root, nar, vend}:
      M.Git{take.url(was, url), rev, tag, root, nar, vend}

# a shared entry taking what a section says, keeping the path it was written
# with when the repository is the same
def take(+entry: M.Dep, +now: M.Dep) -> M.Dep:
  M.Dep{name, _h, _f, src} = entry
  M.Dep{_n, hash, file, got} = now
  M.Dep{name, hash, file, take.src(src, got)}

# the entry the first of these sections says, or the one there was
def taken.first(ds: List<&2, M.Dep>, +entry: M.Dep) -> M.Dep:
  match ds:
    case []:
      entry
    case hd <> _tl:
      take(entry, hd)

# a shared entry after the plan
def entry.after(+entry: M.Dep, +run: Run, +bs: List<&2, Both>) -> M.Dep:
  +at = J.dep.at("", entry)
  taken.first(List.append(&2, M.Dep, moved.all(bs, run, True{}, at), moved.all(bs, run, False{}, at)), entry)

# every shared entry after the plan
def entries.after(ds: List<&2, M.Dep>, +run: Run, +bs: List<&2, Both>) -> List<&2, M.Dep>:
  match ds:
    case []:
      []
    case hd <> tl:
      entry.after(hd, run, bs) <> entries.after(tl, run, bs)

# ---------------------------------------------------------------------------
# a ledger folded back

# a section as the folded ledger in `dir` writes it: `workspace = true` when
# the one it had took the shared entry and this one is still of it
def fold.at(bare: Bool, +dep: M.Dep) -> M.Dep:
  match bare:
    case True{}:
      M.Dep{M.dep.name(dep), "", "", M.Member{"", ""}}
    case False{}:
      dep

# whether the section the ledger had under this key took a shared entry
def takes.had(was: List<&2, M.Dep>, +name: String) -> Bool:
  J.takes(was, name)

# whether the workspace shares this section's key, and the section is still
# of the shared entry's version
def stays(+shared: List<&2, M.Dep>, +dir: String, +dep: M.Dep) -> Bool:
  Bool.and(Sh.has(shared, M.dep.name(dep)),
    Bool.not(differs(J.dep.at(dir, dep), J.dep.at("", M.find(shared, M.dep.name(dep))))))

def fold.dep(+was: List<&2, M.Dep>, +shared: List<&2, M.Dep>, +dir: String, +dep: M.Dep) -> M.Dep:
  fold.at(Bool.and(takes.had(was, M.dep.name(dep)), stays(shared, dir, dep)), dep)

def fold.deps(+was: List<&2, M.Dep>, +shared: List<&2, M.Dep>, +dir: String, ds: List<&2, M.Dep>) -> List<&2, M.Dep>:
  match ds:
    case []:
      []
    case hd <> tl:
      fold.dep(was, shared, dir, hd) <> fold.deps(was, shared, dir, tl)

def fold.manifest(+was: List<&2, M.Dep>, +shared: List<&2, M.Dep>, +dir: String, mm: M.Manifest) -> M.Manifest:
  M.Manifest{name, entry, bin, hub, pubas, pubver, ds, ts} = mm
  M.Manifest{name, entry, bin, hub, pubas, pubver, fold.deps(was, shared, dir, ds), ts}

# why a section of the folded ledger in `dir` asks for another version than
# the shared entry of its key, "" when none does
def odd(ds: List<&2, M.Dep>, +shared: List<&2, M.Dep>, +dir: String) -> String:
  match ds:
    case []:
      ""
    case +hd <> tl:
      +entry = M.find(shared, M.dep.name(hd))
      Sh.first(Bool.pick(String,
          Bool.and(Sh.has(shared, M.dep.name(hd)),
            Bool.and(Bool.not(Sh.bare(hd)), differs(J.dep.at(dir, hd), J.dep.at("", entry)))),
          J.shared.odd.why(led.path(dir), J.dep.at(dir, hd), J.dep.at("", entry)), ""),
        odd(tl, shared, dir))

# what becomes of one ledger: its directory, whether it is left other than it
# was, its text then, and why it cannot be left so
type Folded is Data:
  Folded{dir: String, moved: Bool, text: String, why: String}

# the first reason a ledger cannot be left as folded, "" for none
def why(fs: List<&2, Folded>) -> String:
  match fs:
    case []:
      ""
    case Folded{_d, _m, _t, +here} <> tl:
      Sh.first(here, why(tl))

# the manifest the plan leaves a ledger, its own when the plan writes none
def after.pick(put: Bool, +text: String, +was: M.Manifest) -> M.Read:
  match put:
    case True{}:
      M.parse(text)
    case False{}:
      M.Good{was}

# the manifest the plan leaves a ledger
def after(wr: Wrote, +was: M.Manifest) -> M.Read:
  Wrote{put, text} = wr
  after.pick(put, text, was)

# the folded ledger's text: the one it had when nothing of it moved, and
# otherwise rendered, the root's with its `[workspace]` table
def fold.text(same: Bool, +old: String, new: String) -> String:
  match same:
    case True{}:
      old
    case False{}:
      new

def fold.render(root: Bool, +mm: M.Manifest, +spec: W.Spec, +old: String) -> String:
  match root:
    case True{}:
      Up.root.text(mm, spec, W.root.of(old))
    case False{}:
      Rend.show(mm)

def fold.good(
  rd: M.Read,
  +dir: String,
  +old: String,
  +was: M.Manifest,
  +shared: List<&2, M.Dep>,
  +spec: W.Spec,
  +kept: Bool
) -> Folded:
  match rd:
    case M.Bad{why}:
      Folded{dir, False{}, old, why}
    case M.Good{mm}:
      +next = fold.manifest(J.deps.of(was), shared, dir, mm)
      +same = Bool.and(String.eq(Rend.show(next), Rend.show(was)), Bool.or(Bool.not(String.is_empty(dir)), kept))
      Folded{dir, Bool.not(same), fold.text(same, old, fold.render(String.is_empty(dir), next, spec, old)),
        odd(J.deps.of(next), shared, dir)}

def fold.read(
  rd: M.Read,
  +dir: String,
  +old: String,
  +wr: Wrote,
  +shared: List<&2, M.Dep>,
  +spec: W.Spec,
  +kept: Bool
) -> Folded:
  match rd:
    case M.Bad{_why}:
      Folded{dir, False{}, old, ""}
    case M.Good{+was}:
      fold.good(after(wr, was), dir, old, was, shared, spec, kept)

# one ledger folded back, `shared` the entries after the plan and `kept`
# whether they are the ones there were
def fold.one(led: Both, +shared: List<&2, M.Dep>, +spec: W.Spec, +kept: Bool) -> Folded:
  Both{+dir, +book, wr} = led
  fold.read(M.parse(Book.text(book)), dir, Book.text(book), wr, shared, spec, kept)

def fold.all(bs: List<&2, Both>, +shared: List<&2, M.Dep>, +spec: W.Spec, +kept: Bool) -> List<&2, Folded>:
  match bs:
    case []:
      []
    case hd <> tl:
      fold.one(hd, shared, spec, kept) <> fold.all(tl, shared, spec, kept)

# ---------------------------------------------------------------------------
# the plan with its writes folded

# the line that says a ledger moved ends so
def said(+path: String) -> String:
  ": moved in " ++ path ++ " too"

# a write of a ledger, folded: its folded text, or nothing when the ledger is
# left as it was and is not the command's own
def put.one(keep: Bool, +path: String, +text: String, rest: List<&2, LP.Effect>) -> List<&2, LP.Effect>:
  match keep:
    case True{}:
      LP.Write{path, text} <> rest
    case False{}:
      rest

# the names of the shared entries that are not the ones there were
def names.moved(was: List<&2, M.Dep>, +now: List<&2, M.Dep>) -> List<&2, String>:
  match was:
    case []:
      []
    case +hd <> tl:
      +rest = names.moved(tl, now)
      Bool.pick(List<&2, String>, String.eq(Rend.dep(hd), Rend.dep(M.find(now, M.dep.name(hd)))),
        rest, M.dep.name(hd) <> rest)

# the write of a ledger's path, folded: its folded text, at that ledger's
# place among the ledgers, or the write as it was for any other path
def write.choose(found: Bool, here: List<&2, LP.Effect>, other: List<&2, LP.Effect>) -> List<&2, LP.Effect>:
  match found:
    case True{}:
      here
    case False{}:
      other

# the write of a ledger's path, folded at that ledger's place among them
def write.in(
  fs: List<&2, Folded>,
  +run: Run,
  +path: String,
  +text: String,
  +rest: List<&2, LP.Effect>
) -> List<&2, LP.Effect>:
  match fs:
    case []:
      LP.Write{path, text} <> rest
    case Folded{+dir, moved, folded, _why} <> tl:
      write.choose(hit(run, dir, path), put.one(Bool.or(moved, here(run, dir)), path, folded, rest),
        write.in(tl, run, path, text, rest))

# whether a line says a ledger moved that was left as it was
def stale(fs: List<&2, Folded>, +line: String) -> Bool:
  match fs:
    case []:
      False{}
    case Folded{+dir, moved, _t, _why} <> tl:
      +rest = stale(tl, line)
      Bool.or(Bool.and(Bool.not(moved), String.ends_with(line, said(led.path(dir)))), rest)

def say.put(drop: Bool, +line: String, rest: List<&2, LP.Effect>) -> List<&2, LP.Effect>:
  match drop:
    case True{}:
      rest
    case False{}:
      LP.Say{line} <> rest

def fold.effect(
  effect: LP.Effect,
  +fs: List<&2, Folded>,
  +run: Run,
  rest: List<&2, LP.Effect>
) -> List<&2, LP.Effect>:
  match effect:
    case LP.Write{path, text}:
      write.in(fs, run, path, text, rest)
    case LP.Lay{pl, hash, files}:
      LP.Lay{pl, hash, files} <> rest
    case LP.Drop{hash}:
      LP.Drop{hash} <> rest
    case LP.Say{+line}:
      say.put(stale(fs, line), line, rest)
    case LP.Name{nv, hash}:
      LP.Name{nv, hash} <> rest

def fold.effects(es: List<&2, LP.Effect>, +fs: List<&2, Folded>, +run: Run) -> List<&2, LP.Effect>:
  match es:
    case []:
      []
    case hd <> tl:
      rest = fold.effects(tl, fs, run)
      fold.effect(hd, fs, run, rest)

# a ledger that moved and that the plan writes nowhere: written, and said to
# have moved, by the names of the shared entries that did
def late.put(
  need: Bool,
  +names: String,
  +path: String,
  +shown: String,
  +text: String,
  rest: List<&2, LP.Effect>
) -> List<&2, LP.Effect>:
  match need:
    case True{}:
      LP.Write{path, text} <> (LP.Say{names ++ said(shown)} <> rest)
    case False{}:
      rest

def late.written(wr: Wrote) -> Bool:
  Wrote{put, _text} = wr
  put

# every moved ledger the plan writes nowhere, written
def late(
  fs: List<&2, Folded>,
  +run: Run,
  +es: List<&2, LP.Effect>,
  +names: String
) -> List<&2, LP.Effect>:
  match fs:
    case []:
      []
    case Folded{+dir, moved, text, _why} <> tl:
      +path = seat(run, dir)
      rest = late(tl, run, es, names)
      late.put(Bool.and(moved, Bool.not(late.written(wrote(es, path, seat.own(here(run, dir), path),
        Wrote{False{}, ""})))), names, path, led.path(dir), text, rest)

# the plan folded, once it is known whether a ledger cannot be left so
def fold.plan(
  fine: Bool,
  +why: String,
  +fs: List<&2, Folded>,
  +run: Run,
  +es: List<&2, LP.Effect>,
  +names: String,
  outcome: LP.Outcome
) -> LP.Plan:
  match fine:
    case True{}:
      LP.Plan{List.append(&2, LP.Effect, late(fs, run, es, names), fold.effects(es, fs, run)), outcome}
    case False{}:
      LP.Plan{[], LP.Refused{why ++ AR.tail()}}

# the plan folded, the shared entries after it known
def fold.with(
  +fs: List<&2, Folded>,
  +run: Run,
  +es: List<&2, LP.Effect>,
  +names: String,
  outcome: LP.Outcome
) -> LP.Plan:
  +bad = why(fs)
  fold.plan(String.is_empty(bad), bad, fs, run, es, names, outcome)

# a `[workspace]` table sharing these
def spec.sharing(spec: W.Spec, sh: List<&2, M.Dep>) -> W.Spec:
  W.Spec{es, ex, _was} = spec
  W.Spec{es, ex, sh}

def fold.entries(
  +next: List<&2, M.Dep>,
  +was: List<&2, M.Dep>,
  +spec: W.Spec,
  +run: Run,
  +bs: List<&2, Both>,
  pl: LP.Plan
) -> LP.Plan:
  LP.Plan{+es, outcome} = pl
  +names = names.moved(was, next)
  fold.with(fold.all(bs, next, spec.sharing(spec, next), List.is_empty(&2, String, names)), run, es,
    String.join(names, ", "), outcome)

# the plan folded over the workspace's ledgers
def fold.over(+was: List<&2, M.Dep>, +spec: W.Spec, +run: Run, +bs: List<&2, Both>, +pl: LP.Plan) -> LP.Plan:
  fold.entries(entries.after(was, run, bs), was, spec, run, bs, pl)

# a plan that refuses writes nothing, and is left as it is
def fold.if(
  skip: Bool,
  +spec: W.Spec,
  +book: Book.Book,
  +fs: List<&2, J.Found>,
  +run: Run,
  +pl: LP.Plan
) -> LP.Plan:
  match skip:
    case True{}:
      pl
    case False{}:
      LP.Plan{+es, outcome} = pl
      fold.over(W.shared.of(Book.text(book)), spec, run, both(run, leds(spec, book, fs), es), LP.Plan{es, outcome})

# whether a plan ends in a refusal
def refused(pl: LP.Plan) -> Bool:
  LP.Plan{_es, outcome} = pl
  match outcome:
    case LP.Success{}:
      False{}
    case LP.Refused{_why}:
      True{}

# the plan folded over a workspace that can be read, and otherwise a refusal
# that says why it cannot: an entry that cannot be shared, a shared name that
# is a member's too, or a section that asks for another version
def fold.fine(
  fine: Bool,
  +why: String,
  +spec: W.Spec,
  +book: Book.Book,
  +fs: List<&2, J.Found>,
  +run: Run,
  +pl: LP.Plan
) -> LP.Plan:
  match fine:
    case False{}:
      LP.Plan{[], LP.Refused{why ++ AR.tail()}}
    case True{}:
      LP.Plan{+es, outcome} = pl
      fold.if(refused(LP.Plan{es, outcome}), spec, book, fs, run, LP.Plan{es, outcome})

# once the root's `[workspace]` table is read
def fold.spec(rd: W.Read, +book: Book.Book, +fs: List<&2, J.Found>, +run: Run, +pl: LP.Plan) -> LP.Plan:
  match rd:
    case W.Lone{}:
      pl
    case W.Bad{_why}:
      pl
    case W.Root{+spec}:
      +why = J.shared.why(J.shared.read(book), J.written(book, fs))
      fold.fine(String.is_empty(why), why, spec, book, fs, run, pl)

# once it is known whether the workspace shares anything
def fold.root(none: Bool, +root: Rel.Rooted, pl: LP.Plan) -> LP.Plan:
  match none:
    case True{}:
      pl
    case False{}:
      Rel.Rooted{at, rel, +book, fs, _listing, _lock} = root
      fold.spec(W.spec.of(Book.text(book)), book, fs, Run{at, W.segs.text(rel)}, pl)

# the plan of a command run in `ws` over the workspace written out, folded
# back into the workspace as it is
def folded(ws: Rel.Ws, +pl: LP.Plan) -> LP.Plan:
  match ws:
    case Rel.Own{}:
      pl
    case Rel.Inside{+root}:
      fold.root(none(root), root, pl)
