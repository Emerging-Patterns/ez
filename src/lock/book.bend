# lock/book: ez.toml read with the pins its lock holds
# (laws/AskReadsWithItsPin.bend, laws/OldLedgerReadsAlone.bend,
# laws/LockPinsReadBack.bend). ez.toml says what a person asked for: a hub
# package's `<name>@<version>`, or a repo and a tag or a commit. ez.lock.toml
# says what that resolved to, under the same table name. A ledger is the two
# together, so a command reads both files into one `Book` and takes the
# ledger from that. The design is docs/rfc/ez-lock-pins.md.
#
# A section is an ask, and the lock's record of the same name answers it when
# it agrees with everything the ask says. The ask then reads with the
# record's hash, commit, root, NAR hash and entry. A record that answers
# another ask is not used, so editing one section opens that one and no
# other. A section that holds its own pin, as every section ez wrote before
# the lock held them does, is read as it is, whatever the lock says.
import Base
import ../toml/toml.bend as T
import ../pkg/path.bend as Path
import ../ledger/manifest.bend as M
import ./lock.bend as L

# a ledger as it is on disk: ez.toml's text, the directory it is in from the
# lock's, "" for the same one, and the lock's pins. In a workspace the lock is
# the root's, so a member's ez.toml is in a directory under it.
type Book is Data:
  Book{text: String, dir: String, held: L.Pins}

# ez.toml's text
def text(book: Book) -> String:
  Book{tt, _dir, _held} = book
  tt

# the directory it is in, from the lock's
def dir(book: Book) -> String:
  Book{_text, dd, _held} = book
  dd

# the pins beside it
def held(book: Book) -> L.Pins:
  Book{_text, _dir, pn} = book
  pn

# the same ez.toml, read with other pins
def pin(book: Book, pins: L.Pins) -> Book:
  Book{tt, dd, _held} = book
  Book{tt, dd, pins}

# no pins, which is what a project with no lock holds
def none() -> L.Pins:
  L.Pins{[], []}

# ez.toml's text on its own, as a command that writes every pin into it
# leaves it
def alone(toml: String) -> Book:
  Book{toml, "", none()}

# the pins a lock's text records. One that does not parse holds those that
# were read, which leaves the rest of the asks open.
def pins.read(lock: String) -> L.Pins:
  +ss = T.sects(T.parse(lock))
  L.Pins{M.deps(ss), M.tools(ss)}

# ez.toml's text, in a directory under the lock's, with that lock's text
def book(toml: String, dir: String, lock: String) -> Book:
  Book{toml, dir, pins.read(lock)}

# the two files as they were read, None when there is no ez.toml. A missing
# lock is an empty one.
def of.files(toml: Maybe<&2, String>, +dir: String, lock: Maybe<&2, String>) -> Maybe<&2, Book>:
  match toml lock:
    case None{} _:
      None{}
    case Some{tt} None{}:
      Some{alone(tt)}
    case Some{tt} Some{ll}:
      Some{book(tt, dir, ll)}

# ---------------------------------------------------------------------------
# whether a record answers an ask

# a value the ask does not give, or gives as the record has it
def same.if(+asked: String, +rec: String) -> Bool:
  Bool.or(String.is_empty(asked), String.eq(asked, rec))

# whether two repos are one, `./dep` and `dep` among them: the ask's as its
# directory reads it, and the record's as the lock's does
def same.url(+dir: String, +asked: String, +rec: String) -> Bool:
  String.eq(Path.anchor(dir, asked), Path.anchor("", rec))

# a root the ask does not give, which reads as `.`, or gives as the record
# has it
def same.root(+asked: String, +rec: String) -> Bool:
  Bool.or(String.eq(M.root.or(asked), "."), String.eq(M.root.or(asked), M.root.or(rec)))

# whether a record's source is what an ask's asks for. An ask that names no
# package and no repo asks for nothing, so nothing answers it. The tag is compared
# whether or not one is asked for: a record of a tag moves with it, so it
# answers no ask for a commit.
def source.answers(+dir: String, asked: M.Source, rec: M.Source) -> Bool:
  match asked rec:
    case M.Hub{+an} M.Hub{+rn}:
      Bool.and(Bool.not(String.is_empty(an)), String.eq(an, rn))
    case M.Git{+url, +rev, +tag, +root, +nar, _vend} M.Git{+rurl, +rrev, +rtag, +rroot, +rnar, _rvend}:
      Bool.and(Bool.not(String.is_empty(url)), Bool.and(same.url(dir, url, rurl), Bool.and(String.eq(tag, rtag),
        Bool.and(same.if(rev, rrev), Bool.and(same.root(root, rroot), same.if(nar, rnar))))))
    case _ _:
      False{}

# an ask's source with what its record resolved: the repo as ez.toml writes
# it, and whether it is vendored, are the ask's
def source.join(asked: M.Source, rec: M.Source) -> M.Source:
  match asked rec:
    case M.Git{url, _rev, tag, _root, _nar, vend} M.Git{_rurl, rrev, _rtag, rroot, rnar, _rvend}:
      M.Git{url, rrev, tag, M.root.or(rroot), rnar, vend}
    case M.Git{url, rev, tag, root, nar, vend} _:
      M.Git{url, rev, tag, root, nar, vend}
    case M.Hub{named} _:
      M.Hub{named}
    case M.Member{path, named} _:
      M.Member{path, named}

# ---------------------------------------------------------------------------
# a dependency read with its record

# whether a source is a workspace member's
def is.member(source: M.Source) -> Bool:
  match source:
    case M.Hub{_named}:
      False{}
    case M.Git{_url, _rev, _tag, _root, _nar, _vend}:
      False{}
    case M.Member{_path, _named}:
      True{}

# whether a dependency holds its own pin: it has a hash, or it is a workspace
# member's, which has none to hold
def dep.whole(dep: M.Dep) -> Bool:
  M.Dep{_name, hash, _entry, src} = dep
  Bool.or(is.member(src), Bool.not(String.is_empty(hash)))

# whether a record answers a dependency's ask
def dep.answers(+dir: String, asked: M.Dep, rec: M.Dep) -> Bool:
  M.Dep{_an, _ah, +ae, asrc} = asked
  M.Dep{_rn, rh, +re, rsrc} = rec
  Bool.and(Bool.not(String.is_empty(rh)), Bool.and(same.if(ae, re), source.answers(dir, asrc, rsrc)))

# an ask with what its record resolved
def dep.join(asked: M.Dep, rec: M.Dep) -> M.Dep:
  M.Dep{an, _ah, _ae, asrc} = asked
  M.Dep{_rn, rh, re, rsrc} = rec
  M.Dep{an, rh, re, source.join(asrc, rsrc)}

# an ask, joined with its record when it is one that the record answers
def dep.pick(hit: Bool, asked: M.Dep, rec: M.Dep) -> M.Dep:
  match hit:
    case True{}:
      dep.join(asked, rec)
    case False{}:
      asked

# whether an ask reads with its record: it holds no pin, and is answered
def dep.reads(+dir: String, +asked: M.Dep, +rec: M.Dep) -> Bool:
  Bool.and(Bool.not(dep.whole(asked)), dep.answers(dir, asked, rec))

# a dependency with its pin, its own or its record's
def dep.fill(+dir: String, +asked: M.Dep, +rec: M.Dep) -> M.Dep:
  dep.pick(dep.reads(dir, asked, rec), asked, rec)

# every dependency, so
def deps.fill(+dir: String, ds: List<&2, M.Dep>, +recs: List<&2, M.Dep>) -> List<&2, M.Dep>:
  match ds:
    case []:
      []
    case +hd <> tl:
      dep.fill(dir, hd, M.find(recs, M.dep.name(hd))) <> deps.fill(dir, tl, recs)

# ---------------------------------------------------------------------------
# a tool read with its record

# whether a source is one to build from
def source.whole(source: M.Source) -> Bool:
  match source:
    case M.Hub{_named}:
      True{}
    case M.Git{_url, rev, _tag, _root, nar, _vend}:
      Bool.and(Bool.not(String.is_empty(rev)), Bool.not(String.is_empty(nar)))
    case M.Member{_path, _named}:
      True{}

# whether a tool reads with its record: it holds no pin, and the record holds
# one for what it asks. Its entry and its binary are the ask's own, since the
# lock resolves neither.
def tool.reads(+dir: String, asked: M.Source, +rec: M.Source) -> Bool:
  +src = asked
  Bool.and(Bool.not(source.whole(src)), Bool.and(source.whole(rec), source.answers(dir, src, rec)))

# a tool's source, joined with its record's when it reads with it
def tool.pick(hit: Bool, asked: M.Source, rec: M.Source) -> M.Source:
  match hit:
    case True{}:
      source.join(asked, rec)
    case False{}:
      asked

# a tool with its pin, its own or its record's
def tool.fill(+dir: String, asked: M.Cli, rec: M.Cli) -> M.Cli:
  M.Cli{name, entry, bin, +asrc} = asked
  +rsrc = M.tool.source(rec)
  M.Cli{name, entry, bin, tool.pick(tool.reads(dir, asrc, rsrc), asrc, rsrc)}

# whether a record is the pin of what a tool asks for now. It answers the
# source, and it has the ask's entry and binary, which `ez lock` copies.
def tool.held(+dir: String, asked: M.Cli, rec: M.Cli) -> Bool:
  M.Cli{_an, ae, ab, asrc} = asked
  M.Cli{_rn, re, rb, rsrc} = rec
  Bool.and(String.eq(ae, re), Bool.and(String.eq(ab, rb), source.answers(dir, asrc, rsrc)))

# every tool, so
def tools.fill(+dir: String, ts: List<&2, M.Cli>, +recs: List<&2, M.Cli>) -> List<&2, M.Cli>:
  match ts:
    case []:
      []
    case +hd <> tl:
      tool.fill(dir, hd, M.tool.find(recs, M.tool.name(hd))) <> tools.fill(dir, tl, recs)

# ---------------------------------------------------------------------------
# the ledger

# a name when its dependency holds no pin, or the rest's
def open.pick(own: Bool, name: String, rest: String) -> String:
  match own:
    case True{}:
      rest
    case False{}:
      "deps." ++ name

# the section of the first dependency with no pin, "" when each has one
def open(ds: List<&2, M.Dep>) -> String:
  match ds:
    case []:
      ""
    case +hd <> tl:
      open.pick(dep.whole(hd), M.dep.name(hd), open(tl))

# a ledger every dependency of which is pinned, or why it cannot be read
def settle.go(done: Bool, name: String, mm: M.Manifest) -> M.Read:
  match done:
    case True{}:
      M.Good{mm}
    case False{}:
      M.Bad{name ++ " has no hash, and ez.lock.toml holds none for what it asks; run `ez lock`"}

# a filled ledger, once each dependency is known to have a pin
def settle(mm: M.Manifest) -> M.Read:
  M.Manifest{name, entry, bin, hub, pubas, pubver, +ds, ts} = mm
  +gap = open(ds)
  settle.go(String.is_empty(gap), gap, M.Manifest{name, entry, bin, hub, pubas, pubver, ds, ts})

# a ledger's asks with the pins that answer them
def fill(+dir: String, mm: M.Manifest, pn: L.Pins) -> M.Manifest:
  M.Manifest{name, entry, bin, hub, pubas, pubver, ds, ts} = mm
  L.Pins{+rds, +rts} = pn
  M.Manifest{name, entry, bin, hub, pubas, pubver, deps.fill(dir, ds, rds), tools.fill(dir, ts, rts)}

# asks that were read in a directory, with their pins
def pinned(+dir: String, asks: M.Read, pn: L.Pins) -> M.Read:
  match asks:
    case M.Bad{why}:
      M.Bad{why}
    case M.Good{mm}:
      settle(fill(dir, mm, pn))

# asks that were read, with the pins that answer them, and the open ones as
# they are
def filled(+dir: String, asks: M.Read, pn: L.Pins) -> M.Read:
  match asks:
    case M.Bad{why}:
      M.Bad{why}
    case M.Good{mm}:
      M.Good{fill(dir, mm, pn)}

# ez.toml with its pins, whether or not each ask has one. `ez lock` reads
# this, since resolving the ones that have none is its job (lock/open.bend).
def asked(book: Book) -> M.Read:
  Book{tt, +dir, pn} = book
  filled(dir, M.parse(tt), pn)

# the ledger, which every other command reads: an ask with no pin refuses it.
# `ez add` and `ez remove` resolve theirs first (ws/opened.bend), and read it
# with what that found.
def read(book: Book) -> M.Read:
  Book{tt, +dir, pn} = book
  pinned(dir, M.parse(tt), pn)
