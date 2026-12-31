# ws/moved: a workspace member imported by its hash, once its hash moved
# (laws/HashedMemberMovesCascade.bend). A member that publishes under no
# name is imported by its `0x` hash, and editing it moves that hash, so an
# import line written before the edit names the hash the lock being
# rewritten records for it. A plain lock writes no source
# (laws/PlainLockKeepsLedger.bend), so it refuses, before it asks anything,
# and names the upgrade that rewrites the line. That upgrade rewrites every
# line naming a moved member's recorded hash, the way an upgrade rewrites a
# moved dependency's (laws/UpgradeRewritesImports.bend,
# laws/RewriteKeepsOtherLines.bend), and since a member whose files it
# rewrote has a new hash in turn, it goes round again until no member it
# moves moves any further. An upgrade rewrites import lines of its own, for
# the dependencies it moves, so a member whose files hold one has a new hash
# before any member's line is rewritten: the rounds begin from the files as
# the dependencies' moves leave them, against the members as they were
# before. A member that publishes under a name is imported by it, so the
# upgrade moves the lines naming the hash the lock records for such a member,
# or a name it no longer goes by, to the name it goes by now
# (laws/MemberVersionMovesImports.bend). A tree under `.ez/` is a package's and
# not the project's, so no line of one is judged or rewritten. Everything here is pure: ws/up.bend
# plans with it.
import Base
import ../ledger/manifest.bend as M
import ../ledger/upgrade.bend as U
import ../lock/lock.bend as L
import ../lock/world.bend as LW
import ../lock/book.bend as Book
import ../lock/plan.bend as LP
import ../pkg/pkg.bend as K
import ../add/moves.bend as Mvs
import ../ez/named.bend as Named
import ../toml/toml.bend as T
import ./joint.bend as J

# a member's package: the directory it is written from, the name the joint
# ledger gives it ("" where the lock is read, which records none), and its
# hash. In the list of what an import line may name for a member, `name` is
# the name the line moves to ("" for the member's hash) and `hash` is what
# the line names, a hash or a `<name>@<version>`.
type Held is Data:
  Held{path: String, name: String, hash: String}

# a member whose hash moves: its name, the hash the lock records, and the
# hash it has now
type Shift is Data:
  Shift{name: String, old: String, new: String}

# ---------------------------------------------------------------------------
# what the lock records, and what the members are now

# a package of the lock being rewritten, when it is a member's
def locked.src(src: L.Src, +hash: String) -> List<&2, Held>:
  match src:
    case L.Hub{}:
      []
    case L.Git{_url, _rev, _entry, _root, _nar, _tag}:
      []
    case L.Member{path, _entry}:
      [Held{path, "", hash}]

# every member package of a lock's packages
def locked.all(ps: List<&2, L.Pack>) -> List<&2, Held>:
  match ps:
    case []:
      []
    case L.Pack{+hash, src, _files} <> tl:
      List.append(&2, Held, locked.src(src, hash), locked.all(tl))

# every member package the lock being rewritten records, from its text
def locked(+text: String) -> List<&2, Held>:
  locked.all(L.packs(T.sects(T.parse(text))))

# a dependency of the joint ledger, when it is a member's
def now.src(src: M.Source, +name: String, +hash: String) -> List<&2, Held>:
  match src:
    case M.Hub{_nv}:
      []
    case M.Git{_url, _rev, _tag, _root, _nar, _vend}:
      []
    case M.Member{path, _nv}:
      [Held{path, name, hash}]

# every member the joint ledger depends on
def now.all(ds: List<&2, M.Dep>) -> List<&2, Held>:
  match ds:
    case []:
      []
    case M.Dep{+nn, +hh, _ee, src} <> tl:
      List.append(&2, Held, now.src(src, nn, hh), now.all(tl))

# every member the joint ledger depends on, or none when there is none
def now(jj: J.Joint) -> List<&2, Held>:
  match jj:
    case J.Lone{}:
      []
    case J.Clash{_why}:
      []
    case J.Joint{mm}:
      now.all(J.deps.of(mm))

# the directory a member is written from
def held.path(hd: Held) -> String:
  Held{hp, _hn, _hh} = hd
  hp

# the member written from a directory, once it is known whether the head is
def at.pick(hit: Bool, hd: Held, rest: Maybe<&2, Held>) -> Maybe<&2, Held>:
  match hit:
    case True{}:
      Some{hd}
    case False{}:
      rest

# the first member written from a directory, or none
def at(hs: List<&2, Held>, +path: String) -> Maybe<&2, Held>:
  match hs:
    case []:
      None{}
    case +hd <> tl:
      rest = at(tl, path)
      at.pick(String.eq(held.path(hd), path), hd, rest)

# a member's hash, or "" for none
def hash.of(found: Maybe<&2, Held>) -> String:
  match found:
    case None{}:
      ""
    case Some{hd}:
      Held{_hp, _hn, hh} = hd
      hh

# ---------------------------------------------------------------------------
# which members move

# a move kept, once it is known whether it is one
def move.put(hit: Bool, +name: String, +old: String, +new: String, rest: List<&2, Shift>) -> List<&2, Shift>:
  match hit:
    case True{}:
      Shift{name, old, new} <> rest
    case False{}:
      rest

# the member the lock records at a directory, against what it is now: it
# moves when its hash is not the one the lock records, and it is chosen
# (`--package`, or every member when none is given) or its hash is not the
# one it had before any line was rewritten, which is a member whose files
# the upgrade rewrote
def move.found(
  found: Maybe<&2, Held>,
  +base: String,
  +old: String,
  +only: String,
  rest: List<&2, Shift>
) -> List<&2, Shift>:
  match found:
    case None{}:
      rest
    case Some{hd}:
      Held{_hp, +name, +new} = hd
      move.put(Bool.and(Bool.not(String.eq(new, old)),
        Bool.or(U.chosen(only, name), Bool.not(String.eq(new, base)))), name, old, new, rest)

# a member that moves to the name it goes by, `to`: chosen, or rewritten by
# the upgrade, which its hash tells, whatever it is named
def move.named(
  found: Maybe<&2, Held>,
  +to: String,
  +base: String,
  +old: String,
  +only: String,
  rest: List<&2, Shift>
) -> List<&2, Shift>:
  match found:
    case None{}:
      rest
    case Some{hd}:
      Held{hp, name, hash} = hd
      move.found(Some{Held{hp, name, to}}, Bool.pick(String, String.eq(hash, base), to, ""), old, only, rest)

# one thing a line may name, against its member as it is now: moved to the
# member's name when it has one, and to its hash otherwise
def move.aim(
  bare: Bool,
  +to: String,
  found: Maybe<&2, Held>,
  +base: String,
  +old: String,
  +only: String,
  rest: List<&2, Shift>
) -> List<&2, Shift>:
  match bare:
    case True{}:
      move.found(found, base, old, only, rest)
    case False{}:
      move.named(found, to, base, old, only, rest)

# every member the lock records that moves: `now` the members as they are,
# `base` as they were before any line was rewritten
def moves(
  old: List<&2, Held>,
  +now: List<&2, Held>,
  +base: List<&2, Held>,
  +only: String
) -> List<&2, Shift>:
  match old:
    case []:
      []
    case Held{+path, +to, +hash} <> tl:
      rest = moves(tl, now, base, only)
      move.aim(String.is_empty(to), to, at(now, path), hash.of(at(base, path)), hash, only, rest)

# the moves as the rewrites they make
def swaps(ms: List<&2, Shift>) -> List<&2, U.Swap>:
  match ms:
    case []:
      []
    case Shift{_name, old, new} <> tl:
      U.Swap{old, new} <> swaps(tl)

# every committed file with every moved hash rewritten
def rewrite(+ss: List<&2, U.Swap>, fs: List<&2, K.Source>) -> List<&2, K.Source>:
  match fs:
    case []:
      []
    case K.Source{+at, text} <> tl:
      K.Source{at, Mvs.next(at, ss, text)} <> rewrite(ss, tl)

# ---------------------------------------------------------------------------
# a plain lock: a line naming a moved member's recorded hash

# how a message says what a line names: a name holds an `@`, a hash none
def stale.by.pick(named: Bool, +old: String) -> String:
  match named:
    case True{}:
      "as " ++ old
    case False{}:
      "by " ++ old ++ ", the hash the lock records for it"

def stale.by(+old: String) -> String:
  stale.by.pick(String.contains(old, "@"), old)

# why a file stops a plain lock: the first move one of its lines names
def stale.moves(ms: List<&2, Shift>, +at: String, +text: String) -> String:
  match ms:
    case []:
      ""
    case Shift{+name, +old, +new} <> tl:
      rest = stale.moves(tl, at, text)
      Bool.pick(String, String.eq(U.reimport.many([U.Swap{old, new}], text), text), rest,
        "ez: " ++ at ++ " imports workspace member " ++ name ++ " " ++ stale.by(old) ++
          ", and the member is " ++ new ++ " now; ez lock --upgrade --package " ++ name ++ " rewrites the import")

# why a plain lock refuses: the first committed file with a line naming a
# moved member's recorded hash, "" when none does
def stale(+ms: List<&2, Shift>, fs: List<&2, K.Source>) -> String:
  match fs:
    case []:
      ""
    case K.Source{+at, +text} <> tl:
      +here = stale.moves(ms, at, text)
      rest = stale(ms, tl)
      Bool.pick(String, String.is_empty(here), rest, here)

# the members of a ledger, as the joint ledger renders them
def now.read(rd: M.Read) -> List<&2, Held>:
  match rd:
    case M.Bad{_why}:
      []
    case M.Good{mm}:
      now.all(J.deps.of(mm))

# and of the World's ledger
def now.ledger(ledger: Maybe<&2, Book.Book>) -> List<&2, Held>:
  match ledger:
    case None{}:
      []
    case Some{book}:
      now.read(Book.read(book))

# ---------------------------------------------------------------------------
# what an import line may name for a member

# a member dependency's name, when it has one, at its directory
def nvs.src(src: M.Source) -> List<&2, Held>:
  match src:
    case M.Hub{_nv}:
      []
    case M.Git{_url, _rev, _tag, _root, _nar, _vend}:
      []
    case M.Member{path, +nv}:
      Bool.pick(List<&2, Held>, String.is_empty(nv), [], [Held{path, "", nv}])

# the name each member is imported by now, at its directory
def nvs(ds: List<&2, M.Dep>) -> List<&2, Held>:
  match ds:
    case []:
      []
    case M.Dep{_nn, _hh, _ee, src} <> tl:
      List.append(&2, Held, nvs.src(src), nvs(tl))

# a `<name>@<version>` a dependency is recorded under
def recorded.src(src: M.Source) -> List<&2, String>:
  match src:
    case M.Hub{nv}:
      [nv]
    case M.Git{_url, _rev, _tag, _root, _nar, _vend}:
      []
    case M.Member{_path, nv}:
      [nv]

# every name the ledger records a dependency under, a hub package's or a
# member's
def recorded(ds: List<&2, M.Dep>) -> List<&2, String>:
  match ds:
    case []:
      []
    case M.Dep{_nn, _hh, _ee, src} <> tl:
      List.append(&2, String, recorded.src(src), recorded(tl))

# the dependencies of the World's ledger, none when it cannot be read
def deps.read(rd: M.Read) -> List<&2, M.Dep>:
  match rd:
    case M.Bad{_why}:
      []
    case M.Good{mm}:
      J.deps.of(mm)

def deps.ledger(ledger: Maybe<&2, Book.Book>) -> List<&2, M.Dep>:
  match ledger:
    case None{}:
      []
    case Some{book}:
      deps.read(Book.read(book))

# whether a list holds a string
def among(xs: List<&2, String>, +one: String) -> Bool:
  match xs:
    case []:
      False{}
    case hd <> tl:
      rest = among(tl, one)
      Bool.or(String.eq(hd, one), rest)

# the member written under a hash in the lock being rewritten
def path.of(found: Maybe<&2, Held>) -> String:
  match found:
    case None{}:
      ""
    case Some{hd}:
      held.path(hd)

def by.hash(hs: List<&2, Held>, +hash: String) -> Maybe<&2, Held>:
  match hs:
    case []:
      None{}
    case Held{+hp, hn, +hh} <> tl:
      rest = by.hash(tl, hash)
      at.pick(String.eq(hh, hash), Held{hp, hn, hh}, rest)

# one name of the lock being rewritten, as a thing a line may name: a
# member's, moved to the name the member goes by now, unless the ledger still
# records it, as it does a version of a hub package kept beside the member
def named.put(
  drop: Bool,
  +nv: String,
  +path: String,
  +nvs: List<&2, Held>,
  rest: List<&2, Held>
) -> List<&2, Held>:
  match drop:
    case True{}:
      rest
    case False{}:
      Held{path, hash.of(at(nvs, path)), nv} <> rest

# whether a member goes by a name with the name part of this one now
def same.part(+path: String, +nvs: List<&2, Held>, +nv: String) -> Bool:
  String.eq(Named.hub.part(hash.of(at(nvs, path))), Named.hub.part(nv))

# every name the lock being rewritten records for a member that no longer
# publishes under its name part: the others are found where a line has them
# (`strays`)
def named.locked(
  ns: List<&2, L.Name>,
  +packs: List<&2, Held>,
  +rec: List<&2, String>,
  +nvs: List<&2, Held>
) -> List<&2, Held>:
  match ns:
    case []:
      []
    case L.Name{+nv, hash} <> tl:
      rest = named.locked(tl, packs, rec, nvs)
      +path = path.of(by.hash(packs, hash))
      +gone = Bool.or(String.is_empty(path), among(rec, nv))
      named.put(Bool.or(gone, same.part(path, nvs, nv)), nv, path, nvs, rest)

# the names of a lock that move, against the World's ledger
def names.old(+lock: String, +ds: List<&2, M.Dep>) -> List<&2, Held>:
  named.locked(L.names.read(lock), locked(lock), recorded(ds), nvs(ds))

# whether a committed file is under `.ez/`
def laid(src: K.Source) -> Bool:
  K.Source{at, _text} = src
  String.starts_with(at, ".ez/")

def own.put(drop: Bool, src: K.Source, rest: List<&2, K.Source>) -> List<&2, K.Source>:
  match drop:
    case True{}:
      rest
    case False{}:
      src <> rest

# the committed files that are the project's own
def own(fs: List<&2, K.Source>) -> List<&2, K.Source>:
  match fs:
    case []:
      []
    case +hd <> tl:
      rest = own(tl)
      own.put(laid(hd), hd, rest)

def texts.files(fs: List<&2, K.Source>) -> List<&2, String>:
  match fs:
    case []:
      []
    case K.Source{_at, text} <> tl:
      text <> texts.files(tl)

# the names the project's own files import. With no member that has a name no
# file is read.
def written(nvs: List<&2, Held>, fs: List<&2, K.Source>) -> List<&2, String>:
  match nvs:
    case []:
      []
    case _hd <> _tl:
      L.kids.named(texts.files(own(fs)))

# the member published under a name part, once it is known whether the head is
def publisher.pick(hit: Bool, hd: Held, rest: Maybe<&2, Held>) -> Maybe<&2, Held>:
  match hit:
    case True{}:
      Some{hd}
    case False{}:
      rest

# the first member that goes by a name with this part, or none
def publisher(nvs: List<&2, Held>, +part: String) -> Maybe<&2, Held>:
  match nvs:
    case []:
      None{}
    case Held{path, name, +nv} <> tl:
      rest = publisher(tl, part)
      publisher.pick(String.eq(Named.hub.part(nv), part), Held{path, name, nv}, rest)

# one imported name no ledger records: a member's when a member is published
# under its name part, at whatever version the line has
def stray.put(drop: Bool, +nv: String, found: Maybe<&2, Held>, rest: List<&2, Held>) -> List<&2, Held>:
  match drop:
    case True{}:
      rest
    case False{}:
      match found:
        case None{}:
          rest
        case Some{hd}:
          Held{path, _name, to} = hd
          Held{path, to, nv} <> rest

# a list of names judged, with one more unless it is already in it
def judged(known: Bool, +nv: String, +seen: List<&2, String>) -> List<&2, String>:
  match known:
    case True{}:
      seen
    case False{}:
      nv <> seen

# every imported name that is a member's and that no ledger records, each
# once, `seen` the names already judged
def strays(ns: List<&2, String>, +seen: List<&2, String>, +nvs: List<&2, Held>) -> List<&2, Held>:
  match ns:
    case []:
      []
    case +hd <> tl:
      +known = among(seen, hd)
      rest = strays(tl, judged(known, hd, seen), nvs)
      stray.put(known, hd, publisher(nvs, Named.hub.part(hd)), rest)

# the spellings of a list of things a line may name
def spelled(hs: List<&2, Held>) -> List<&2, String>:
  match hs:
    case []:
      []
    case Held{_path, _name, spelling} <> tl:
      spelling <> spelled(tl)

# every name a line may hold that moves: those the lock records for a member
# that changed `publish-as`, which only the lock tells, and those the files import
# that are a member's at a version no ledger records
def names.all(+lock: String, +ds: List<&2, M.Dep>, +files: List<&2, K.Source>) -> List<&2, Held>:
  +known = names.old(lock, ds)
  List.append(&2, Held, known,
    strays(written(nvs(ds), files), List.append(&2, String, spelled(known), recorded(ds)), nvs(ds)))

# a hash a line may name, moved to the name its member goes by, if any
def aim(hs: List<&2, Held>, +nvs: List<&2, Held>) -> List<&2, Held>:
  match hs:
    case []:
      []
    case Held{+path, _name, hash} <> tl:
      Held{path, hash.of(at(nvs, path)), hash} <> aim(tl, nvs)

# a rewrite of every line naming a hash of a member with a name
def idle.swaps(hs: List<&2, Held>) -> List<&2, U.Swap>:
  match hs:
    case []:
      []
    case Held{_path, +to, hash} <> tl:
      +rest = idle.swaps(tl)
      Bool.pick(List<&2, U.Swap>, String.is_empty(to), rest, U.Swap{hash, to} <> rest)

# the hashes of members with no name
def idle.drop(hs: List<&2, Held>) -> List<&2, Held>:
  match hs:
    case []:
      []
    case Held{path, +to, hash} <> tl:
      +rest = idle.drop(tl)
      Bool.pick(List<&2, Held>, String.is_empty(to), Held{path, to, hash} <> rest, rest)

# whether one of these moves rewrites a line of one of these texts
def rewrites(+ss: List<&2, U.Swap>, ts: List<&2, String>) -> Bool:
  match ts:
    case []:
      False{}
    case +hd <> tl:
      rest = rewrites(ss, tl)
      Bool.or(Bool.not(String.eq(U.reimport.many(ss, hd), hd)), rest)

# whether a file imports, by its hash, a member that has a name. With no such
# member no file is read.
def imported(ss: List<&2, U.Swap>, fs: List<&2, K.Source>) -> Bool:
  match ss:
    case []:
      False{}
    case hd <> tl:
      rewrites(hd <> tl, texts.files(fs))

# the hashes that move: those of members with a name only when a file imports
# one, since a move no line takes would only cost the upgrade a round
def used(some: Bool, +hs: List<&2, Held>) -> List<&2, Held>:
  match some:
    case True{}:
      hs
    case False{}:
      idle.drop(hs)

# what an upgrade's import lines may name for a member: the hashes the lock
# records and the members have now, and the names the lock records that no
# ledger records any more
def old.of(+lock: String, +ledger: Maybe<&2, Book.Book>, +files: List<&2, K.Source>) -> List<&2, Held>:
  +ds = deps.ledger(ledger)
  +hs = aim(List.append(&2, Held, locked(lock), now.ledger(ledger)), nvs(ds))
  List.append(&2, Held, used(imported(idle.swaps(hs), own(files)), hs), names.all(lock, ds, files))

# every member that moved since the lock being rewritten, against the
# joint ledger the lock is planned from: a hash the member no longer has, or a
# name it no longer goes by
def moved(+lock: String, +ledger: Maybe<&2, Book.Book>, files: List<&2, K.Source>) -> List<&2, Shift>:
  +now = now.ledger(ledger)
  moves(List.append(&2, Held, locked(lock), names.all(lock, deps.ledger(ledger), files)), now, now, "")

# why the committed files stop a plain lock, "" when they do not
def stale.in(+lock: String, +ledger: Maybe<&2, Book.Book>, +files: List<&2, K.Source>) -> String:
  stale(moved(lock, ledger, files), own(files))

# why a plain lock at a workspace root refuses before it asks anything, ""
# when it does not
def stale.world(+lock: String, world: LW.World) -> String:
  LW.World{_args, ledger, listing, _replies, _ups} = world
  stale.in(lock, ledger, J.files(listing))

# ---------------------------------------------------------------------------
# the upgrade: rewrite, walk again, until nothing moves further

# whether two moves are one
def move.eq(aa: Shift, bb: Shift) -> Bool:
  Shift{an, ao, aw} = aa
  Shift{bn, bo, bw} = bb
  Bool.and(String.eq(an, bn), Bool.and(String.eq(ao, bo), String.eq(aw, bw)))

# whether two lists of moves are one
def moves.eq(aa: List<&2, Shift>, bb: List<&2, Shift>) -> Bool:
  match aa bb:
    case Nil{} Nil{}:
      True{}
    case Nil{} Con{_b, _bt}:
      False{}
    case Con{_a, _at} Nil{}:
      False{}
    case Con{a, at} Con{b, bt}:
      rest = moves.eq(at, bt)
      Bool.and(move.eq(a, b), rest)

# what a round of the upgrade sees: the root's ledger text, every other
# ez.toml git lists, the committed files as they are, the members the lock
# records, the members before any line was rewritten, and `--package`
type Ctx is Data:
  Ctx{book: Book.Book, found: List<&2, J.Found>, files: List<&2, K.Source>, old: List<&2, Held>,
    base: List<&2, Held>, only: String}

# the moves the next round makes: the files rewritten with this round's
# moves, the members walked again over them, and the moves against those
def round(ctx: Ctx, ms: List<&2, Shift>) -> List<&2, Shift>:
  Ctx{+book, +fs, +files, old, base, +only} = ctx
  moves(old, now(J.joint(book, fs, rewrite(swaps(ms), files))), base, only)

# the moves once a round is known to change them or not; the rounds after it
# arrive as a thunk, so the rounds stop where the moves do
def cascade.pick(same: Bool, ms: List<&2, Shift>, rest: Unit -> List<&2, Shift>) -> List<&2, Shift>:
  match same:
    case True{}:
      ms
    case False{}:
      rest(Unit{})

# rounds, under fuel, until one moves no member further
def cascade.go(fuel: Nat, +ctx: Ctx, +ms: List<&2, Shift>) -> List<&2, Shift>:
  match fuel:
    case 0n:
      ms
    case 1n+f:
      +next = round(ctx, ms)
      cascade.pick(moves.eq(ms, next), ms, _u => cascade.go(f, ctx, next))

# the context of an upgrade's rounds
def ctx(+book: Book.Book, +fs: List<&2, J.Found>, +files: List<&2, K.Source>, +lock: String, +only: String) -> Ctx:
  Ctx{book, fs, files, locked(lock), now(J.joint(book, fs, files)), only}

# the members the upgrade moves, from the ones it is asked to. Each round
# moves at least one more member or ends, and a member moves once, so a
# round per member the lock records and one more is fuel enough.
def cascade(+cx: Ctx) -> List<&2, Shift>:
  Ctx{book, fs, files, +old, +base, only} = cx
  cascade.go((List.length(&2, Held, old) + 1n : Nat), Ctx{book, fs, files, old, base, only},
    moves(old, base, base, only))

# every committed file as an upgrade's moves of its dependencies leave it: its
# import lines rewritten, unless it is under `.ez/`
def after.all(+ss: List<&2, U.Swap>, fs: List<&2, K.Source>) -> List<&2, K.Source>:
  match fs:
    case []:
      []
    case K.Source{+at, +text} <> tl:
      K.Source{at, Mvs.next(at, ss, text)} <> after.all(ss, tl)

# and as they are when no dependency moves
def after(ss: List<&2, U.Swap>, fs: List<&2, K.Source>) -> List<&2, K.Source>:
  match ss:
    case []:
      fs
    case hd <> tl:
      after.all(hd <> tl, fs)

# the context of the rounds of an upgrade whose moves of its dependencies are
# `es`: the files as they leave them, against the members as they were before,
# as the ledger the upgrade begins from has them, and what an import line may
# name for one (`old.of`)
def ctx.up(
  +book: Book.Book,
  +fs: List<&2, J.Found>,
  +files: List<&2, K.Source>,
  es: List<&2, U.Swap>,
  +lock: String,
  +only: String,
  +ledger: Maybe<&2, Book.Book>
) -> Ctx:
  Ctx{book, fs, after(es, files), old.of(lock, ledger, files), now.ledger(ledger), only}

# the members the upgrade moves, the rounds begun from the moves already
# found, with the fuel `cascade` gives them
def cascade.from(cx: Ctx, first: List<&2, Shift>) -> List<&2, Shift>:
  Ctx{book, fs, files, +old, base, only} = cx
  cascade.go((1n + List.length(&2, Held, old) : Nat), Ctx{book, fs, files, old, base, only}, first)

# the members an upgrade moves, from the members as its dependencies' moves
# leave them
def cascade.after(+cx: Ctx) -> List<&2, Shift>:
  cascade.from(cx, round(cx, []))

# the joint ledger a cascade made of the files its moves leave, when the last
# one it made is of those
type Joined is Data:
  Unjoined{}
  Joined{files: List<&2, K.Source>, joint: J.Joint}

# the members a cascade moves, and that ledger
type Cascaded is Data:
  Cascaded{moves: List<&2, Shift>, joined: Joined}

def cascaded.moves(cd: Cascaded) -> List<&2, Shift>:
  Cascaded{ms, _joined} = cd
  ms

def cascaded.joined(cd: Cascaded) -> Joined:
  Cascaded{_moves, joined} = cd
  joined

# a round with none moved further made the ledger the moves leave; otherwise
# the rounds go on, `goon`
def cascade.turn(
  same: Bool,
  +ms: List<&2, Shift>,
  goon: Unit -> Cascaded,
  files: List<&2, K.Source>,
  jj: J.Joint
) -> Cascaded:
  match same:
    case True{}:
      Cascaded{ms, Joined{files, jj}}
    case False{}:
      goon(Unit{})

# `cascade.go` from the moves `ms`, keeping the joint ledger of the round that
# ends it
def cascade.rounds(
  fuel: Nat,
  +ms: List<&2, Shift>,
  +book: Book.Book,
  +fs: List<&2, J.Found>,
  +files: List<&2, K.Source>,
  +old: List<&2, Held>,
  +base: List<&2, Held>
) -> Cascaded:
  match fuel:
    case 0n:
      Cascaded{ms, Unjoined{}}
    case 1n++f:
      +after = rewrite(swaps(ms), files)
      +jj = J.joint(book, fs, after)
      +next = moves(old, now(jj), base, "")
      cascade.turn(moves.eq(ms, next), ms, _u => cascade.rounds(f, next, book, fs, files, old, base), after, jj)

# the rounds from the first moves: with none, no file changes, so the ledger
# the members were weighed against is the one left
def cascade.first(
  first: List<&2, Shift>,
  +book: Book.Book,
  +fs: List<&2, J.Found>,
  +files: List<&2, K.Source>,
  +old: List<&2, Held>,
  +base: List<&2, Held>,
  jj: J.Joint
) -> Cascaded:
  match first:
    case []:
      Cascaded{[], Joined{files, jj}}
    case h <> t:
      cascade.rounds((List.length(&2, Held, old) + 1n : Nat), h <> t, book, fs, files, old, base)

# `cascade` of a plain run's context, keeping the joint ledger it ends on
# (laws/WorkspaceAddJoinedOnce.bend)
def cascade.kept(+book: Book.Book, +fs: List<&2, J.Found>, +files: List<&2, K.Source>, +lock: String) -> Cascaded:
  +jj = J.joint(book, fs, files)
  +base = now(jj)
  +old = locked(lock)
  cascade.first(moves(old, base, base, ""), book, fs, files, old, base, jj)

# the texts of one answer
def texts.of(answer: LW.Answer) -> List<&2, String>:
  match answer:
    case LW.Got{_how, _manifest, ss}:
      ss
    case _:
      []

# the texts of the packages some answers give, which for the answers made for
# the members are every file of every member's package
def texts(rs: List<&2, LW.Reply>) -> List<&2, String>:
  match rs:
    case []:
      []
    case LW.Reply{_ask, answer} <> tl:
      List.append(&2, String, texts.of(answer), texts(tl))

# a rewritten file written, when the rewrite changed it and it is not the lock
def edit.put(changed: Bool, +at: String, text: String, +rest: List<&2, LP.Effect>) -> List<&2, LP.Effect>:
  match changed:
    case True{}:
      Bool.pick(List<&2, LP.Effect>, String.eq(at, LP.lockfile()), rest, LP.Write{at, text} <> rest)
    case False{}:
      rest

# every file the moves rewrite, written
def edits(+ss: List<&2, U.Swap>, fs: List<&2, K.Source>) -> List<&2, LP.Effect>:
  match fs:
    case []:
      []
    case K.Source{+at, +text} <> tl:
      +new = Mvs.next(at, ss, text)
      edit.put(Bool.not(String.eq(new, text)), at, new, edits(ss, tl))

# the committed files as the lock is to read them
def sources(fs: List<&2, K.Source>) -> List<&2, LW.Source>:
  match fs:
    case []:
      []
    case K.Source{at, text} <> tl:
      LW.Source{at, text} <> sources(tl)

# the World the upgrade plans on: the committed files rewritten with every
# member's move, `listed`, which the planner rewrites again for the
# dependencies' moves, and the joint ledger and the answers for its members
# made again over them as both leave them, `walked`, so the lock walks each
# member as the upgrade leaves it
def world.moved(
  +jj: J.Joint,
  +fs: List<&2, J.Found>,
  +listed: List<&2, K.Source>,
  +walked: List<&2, K.Source>,
  world: LW.World
) -> LW.World:
  LW.World{args, +ledger, _listing, replies, ups} = world
  LW.World{args, J.joint.book(jj, ledger), LW.Listed{sources(listed)},
    List.append(&2, LW.Reply, replies, J.seeds(jj, J.tree(fs, walked))), ups}
