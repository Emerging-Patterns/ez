# lock/along: the packages that come along with a git dependency
# (laws/MembersComeAlong.bend). A package of a repository may import another
# package of the same repository, by its hash. ez.toml names the one that was
# asked for, and the hub was never given the other. The lock takes it from
# where it is: the checkout of the package that imports it, the same
# repository at the same commit.
#
# It is locked as a git dependency that goes by its own hash, so the lock's
# `[deps]` and `[packages]` tables record it as they do any other, and `ez
# fetch` and nix read it there. ez.toml, which says what a person asked for,
# never names it.
#
# The lock planner (lock/plan.bend) knows nothing of this. It is put to a
# World whose ledger names what came along (`ledger`, `with`), so every law of
# a plain lock is about that one too. What is decided here is what that ledger
# is: the packages the lock being rewritten took along, for as long as the
# ledger still has the commit they are of (`held`), and those of a checkout
# that a hash the hub did not serve is the name of (`next`).
import Base
import ../add/package.bend as Pk
import ../add/plan.bend as AP
import ../git/git.bend as Git
import ../ledger/manifest.bend as M
import ../pkg/path.bend as Path
import ../pkg/pkg.bend as K
import ../relock/relock.bend as R
import ../toml/toml.bend as T
import ../ws/up.bend as U
import ../ws/workspace.bend as Ws
import ./asks.bend as Asks
import ./book.bend as Book
import ./lock.bend as L
import ./plan.bend as P
import ./up.bend as Up
import ./world.bend as W

# a package that may come along: the dependency it is locked as, and its
# tree, when its checkout was read for it
type Came is Data:
  Came{dep: M.Dep, laid: List<&2, Up.Laid>}

# ---------------------------------------------------------------------------
# the ledger with what came along

# whether two sources are one commit of one repository, named by one tag
def same(one: M.Source, other: M.Source) -> Bool:
  match one other:
    case M.Git{url, rev, tag, _root, _nar, _vend} M.Git{ourl, orev, otag, _oroot, _onar, _ovend}:
      Bool.and(String.eq(url, ourl), Bool.and(String.eq(rev, orev), String.eq(tag, otag)))
    case _ _:
      False{}

# whether a dependency is taken from the commit a source names
def beside(ds: List<&2, M.Dep>, +src: M.Source) -> Bool:
  match ds:
    case []:
      False{}
    case hd <> tl:
      rest = beside(tl, src)
      Bool.or(same(M.source.dep(hd), src), rest)

# whether a dependency has this hash
def holds(ds: List<&2, M.Dep>, +hash: String) -> Bool:
  match ds:
    case []:
      False{}
    case hd <> tl:
      rest = holds(tl, hash)
      Bool.or(String.eq(M.dep.hash(hd), hash), rest)

# whether a package comes along with a ledger's dependencies: one of them is
# of its commit, and none is the package itself
def fits(+ds: List<&2, M.Dep>, +dep: M.Dep) -> Bool:
  Bool.and(Bool.not(holds(ds, M.dep.hash(dep))), beside(ds, M.source.dep(dep)))

# the dependencies packages are locked as
def deps(cs: List<&2, Came>) -> List<&2, M.Dep>:
  match cs:
    case []:
      []
    case Came{dep, _laid} <> tl:
      dep <> deps(tl)

# the trees that were read for them
def laids(cs: List<&2, Came>) -> List<&2, Up.Laid>:
  match cs:
    case []:
      []
    case Came{_dep, ls} <> tl:
      List.append(&2, Up.Laid, ls, laids(tl))

# a package in front of the rest, when it is taken
def taken.put(hit: Bool, one: Came, rest: List<&2, Came>) -> List<&2, Came>:
  match hit:
    case True{}:
      one <> rest
    case False{}:
      rest

# the packages that come along with these dependencies, each once
def taken(cs: List<&2, Came>, +ds: List<&2, M.Dep>) -> List<&2, Came>:
  match cs:
    case []:
      []
    case Came{+dep, laid} <> tl:
      +rest = taken(tl, ds)
      taken.put(Bool.and(fits(ds, dep), Bool.not(holds(deps(rest), M.dep.hash(dep)))), Came{dep, laid}, rest)

# the dependencies of a ledger
def deps.of(mm: M.Manifest) -> List<&2, M.Dep>:
  M.Manifest{_name, _entry, _bin, _hub, _pubas, _pubver, ds, _ts} = mm
  ds

# a ledger with these packages after its own dependencies
def joined(mm: M.Manifest, cs: List<&2, Came>) -> M.Manifest:
  M.Manifest{name, entry, bin, hub, pubas, pubver, ds, ts} = mm
  M.Manifest{name, entry, bin, hub, pubas, pubver, List.append(&2, M.Dep, ds, deps(cs)), ts}

# a ledger as a command leaves it for the lock, its pins beside it
def book(+mm: M.Manifest) -> Book.Book:
  Asks.book(Asks.show([], mm), mm)

# the ledger a lock is made from, with what comes along, or as it is when
# nothing does
def ledger.put(cs: List<&2, Came>, +mm: M.Manifest, was: Book.Book) -> Book.Book:
  match cs:
    case []:
      was
    case hd <> tl:
      book(joined(mm, hd <> tl))

# and once it was read. One that does not read is the lock's to refuse.
def ledger.read(led: M.Read, pool: List<&2, Came>, was: Book.Book) -> Book.Book:
  match led:
    case M.Bad{_why}:
      was
    case M.Good{+mm}:
      ledger.put(taken(pool, deps.of(mm)), mm, was)

# the ledger a lock is made from, with those of these packages that come along
# with its dependencies
def ledger(got: Maybe<&2, Book.Book>, pool: List<&2, Came>) -> Maybe<&2, Book.Book>:
  match got:
    case None{}:
      None{}
    case Some{+was}:
      Some{ledger.read(Book.read(was), pool, was)}

# ---------------------------------------------------------------------------
# what a lock took along before

# a dependency in front of the rest, when it goes by its own hash
def held.put(own: Bool, dep: M.Dep, rest: List<&2, Came>) -> List<&2, Came>:
  match own:
    case True{}:
      Came{dep, []} <> rest
    case False{}:
      rest

# the packages a lock's pins record as having come along: the git ones that
# go by their hash
def held(ds: List<&2, M.Dep>) -> List<&2, Came>:
  match ds:
    case []:
      []
    case +hd <> tl:
      held.put(Bool.and(String.eq(M.dep.name(hd), M.dep.hash(hd)), M.source.is_git(M.source.dep(hd))),
        hd, held(tl))

# those of a lock's text
def held.text(lock: String) -> List<&2, Came>:
  held(M.deps(T.sects(T.parse(lock))))

# the ledger a lock begins from, by whether it is an upgrade
def begin.led(up: Bool, led: Maybe<&2, Book.Book>, pool: List<&2, Came>) -> Maybe<&2, Book.Book>:
  match up:
    case True{}:
      led
    case False{}:
      ledger(led, pool)

# a World a lock begins from, with what the lock being rewritten took along.
# An upgrade may move the commit that is of, so it begins as it is, and finds
# what comes along once it has decided.
def begin(+world: W.World, pool: List<&2, Came>) -> W.World:
  W.World{args, led, listing, replies, ups} = world
  W.World{args, begin.led(W.args.upgrade(world), led, pool), listing, replies, ups}

# ---------------------------------------------------------------------------
# the packages of a checkout

# the hashes a package may be imported by: the one its files have, and the
# ones it had when a package was taken without its README, and without its
# LICENSE files too (`W.git.rule`)
def names(+hash: String, +sums: List<&2, K.Item>) -> List<&2, String>:
  +rs = K.readmeless(sums)
  [hash, K.hash_of(rs), K.hash_of(K.bare(rs))]

# a package of a checkout under each of these hashes: a git dependency that
# goes by it, taken from the commit `src` names, and its tree
def came.named(
  ns: List<&2, String>,
  +src: M.Source,
  +entry: String,
  +got: String,
  +manifest: String,
  +ss: List<&2, String>
) -> List<&2, Came>:
  match ns:
    case []:
      []
    case +hd <> tl:
      Came{M.Dep{hd, hd, entry, src}, [Up.Laid{hd, got, manifest, ss}]} <>
        came.named(tl, src, entry, got, manifest, ss)

# a source with the directory a package's paths are written from
def rooted(src: M.Source, root: String) -> M.Source:
  match src:
    case M.Git{url, rev, tag, _root, nar, _vend}:
      M.Git{url, rev, tag, root, nar, False{}}
    case M.Hub{named}:
      M.Hub{named}
    case M.Member{path, named}:
      M.Member{path, named}

# the package a walk made. A walk that made none has none to take.
def came.walked(walk: K.Walked, src: M.Source, +entry: String, +got: String) -> List<&2, Came>:
  match walk:
    case K.Walked{+hash, root, +fs, +sums}:
      came.named(names(hash, sums), rooted(src, root), entry, got, K.manifest_of(sums), K.texts(sums, fs))
    case K.Asks{_at}:
      []
    case K.Refused{_why}:
      []

# the entry the package in a directory of a checkout is walked from
def entry(+fs: List<&2, K.Source>, +dir: List<&2, String>) -> String:
  +at = Ws.segs.text(dir)
  Path.norm(Path.join(at, Git.entry.maybe(K.look(fs, Path.norm(Path.join(at, "ez.toml"))))))

# the package in each of these directories
def came.dirs(ds: List<&2, List<&2, String>>, +src: M.Source, +got: String, +fs: List<&2, K.Source>) -> List<&2, Came>:
  match ds:
    case []:
      []
    case +hd <> tl:
      List.append(&2, Came, came.walked(K.of(entry(fs, hd), fs), src, entry(fs, hd), got),
        came.dirs(tl, src, got, fs))

# every package of a checkout, the one at its top first
def came(+src: M.Source, +got: String, +fs: List<&2, K.Source>) -> List<&2, Came>:
  came.dirs([] <> Ws.dirs.of(Pk.nested(fs)), src, got, fs)

# ---------------------------------------------------------------------------
# what a lock lacks

# a hash the hub was asked for and did not serve
def gone.one(ask: W.Ask, answer: W.Answer) -> List<&2, String>:
  match ask answer:
    case W.Pkg{hash, L.Hub{}, _hub} W.Miss{_why}:
      [hash]
    case _ _:
      []

# every such hash
def gone(rs: List<&2, W.Reply>) -> List<&2, String>:
  match rs:
    case []:
      []
    case W.Reply{ask, answer} <> tl:
      List.append(&2, String, gone.one(ask, answer), gone(tl))

# whether two lists share a hash
def meet(ks: List<&2, String>, +gs: List<&2, String>) -> Bool:
  match ks:
    case []:
      False{}
    case +hd <> tl:
      rest = meet(tl, gs)
      Bool.or(L.seen.holds(gs, hd), rest)

# whether a package's texts import one of these hashes
def lacks(answer: W.Answer, +gs: List<&2, String>) -> Bool:
  match answer:
    case W.Got{_how, _manifest, ss}:
      meet(L.kids(ss), gs)
    case _:
      False{}

# a dependency's source in front of the rest, when it is a git one that is
# not there yet
def lookup.put(hit: Bool, +src: M.Source, rest: List<&2, M.Source>) -> List<&2, M.Source>:
  match hit:
    case True{}:
      src <> rest
    case False{}:
      rest

# whether a commit is among these
def among(srcs: List<&2, M.Source>, +src: M.Source) -> Bool:
  match srcs:
    case []:
      False{}
    case hd <> tl:
      rest = among(tl, src)
      Bool.or(same(hd, src), rest)

# a dependency's source when it is the one, the others' when it is not
def of.hash.at(hit: Bool, src: M.Source, rest: Unit -> M.Source) -> M.Source:
  match hit:
    case True{}:
      src
    case False{}:
      rest(Unit{})

# the source of the dependency with this hash, which is no git one when the
# ledger has none
def of.hash(ds: List<&2, M.Dep>, +hash: String) -> M.Source:
  match ds:
    case []:
      M.Hub{""}
    case M.Dep{_name, dh, _entry, src} <> tl:
      of.hash.at(String.eq(dh, hash), src, _u => of.hash(tl, hash))

# the commits to look in: those of the git dependencies whose package
# imports one of these hashes, each once
def lookup(rs: List<&2, W.Reply>, +ds: List<&2, M.Dep>, +gs: List<&2, String>) -> List<&2, M.Source>:
  match rs:
    case []:
      []
    case W.Reply{ask, answer} <> tl:
      +rest = lookup(tl, ds, gs)
      +src = of.hash(ds, W.ask.hash(ask))
      lookup.put(Bool.and(lacks(answer, gs), Bool.and(M.source.is_git(src), Bool.not(among(rest, src)))), src, rest)

# the commits that were not looked in yet
def fresh(srcs: List<&2, M.Source>, +seen: List<&2, M.Source>) -> List<&2, M.Source>:
  match srcs:
    case []:
      []
    case +hd <> tl:
      lookup.put(Bool.not(among(seen, hd)), hd, fresh(tl, seen))

# the packages that go by one of these hashes
def picked(cs: List<&2, Came>, +gs: List<&2, String>) -> List<&2, Came>:
  match cs:
    case []:
      []
    case Came{+dep, laid} <> tl:
      taken.put(L.seen.holds(gs, M.dep.hash(dep)), Came{dep, laid}, picked(tl, gs))

# ---------------------------------------------------------------------------
# going on

# what is known besides the World: the packages there are to take, and the
# commits whose checkouts were read for them
type Known is Data:
  Known{pool: List<&2, Came>, seen: List<&2, M.Source>}

# what a lock that would end does first: nothing, or it looks in these
# commits, or it goes on with this World
type Next is Data:
  Ends{}
  Search{srcs: List<&2, M.Source>}
  Onward{world: W.World}

# an answer in front of the rest, unless it is about one of these packages
def others.put(hit: Bool, one: W.Reply, rest: List<&2, W.Reply>) -> List<&2, W.Reply>:
  match hit:
    case True{}:
      rest
    case False{}:
      one <> rest

# the answers about any other hash
def others(rs: List<&2, W.Reply>, +ds: List<&2, M.Dep>) -> List<&2, W.Reply>:
  match rs:
    case []:
      []
    case W.Reply{+ask, answer} <> tl:
      others.put(holds(ds, W.ask.hash(ask)), W.Reply{ask, answer}, others(tl, ds))

# the World a plain lock reads with these packages in its ledger: the ledger
# the lock was made from, its sources, and its answers, with the trees read
# for them in place of what was said of their hashes
def with(cs: List<&2, Came>, +mm: M.Manifest, +nx: Up.Next, +world: W.World) -> W.World:
  W.World{args, _ledger, listing, replies, _ups} = world
  +kept = cs
  +now = joined(mm, kept)
  W.World{W.Args{False{}, "", W.here.of(args)}, Some{book(now)}, W.listing.of(nx, listing),
    List.append(&2, W.Reply, W.laid.replies(laids(kept), L.ledger.read(M.Good{now}), M.hub_of(M.Good{now})),
      others(W.replies.of(nx, replies), deps(kept))), []}

# the answers a World holds
def replies(world: W.World) -> List<&2, W.Reply>:
  W.World{_args, _ledger, _listing, rs, _ups} = world
  rs

# with the commits to look in
def next.look(srcs: List<&2, M.Source>) -> Next:
  match srcs:
    case []:
      Ends{}
    case hd <> tl:
      Search{hd <> tl}

# with the packages found, or without any
def next.found(
  cs: List<&2, Came>,
  +mm: M.Manifest,
  +nx: Up.Next,
  +world: W.World,
  srcs: Unit -> List<&2, M.Source>
) -> Next:
  match cs:
    case []:
      next.look(srcs(Unit{}))
    case hd <> tl:
      Onward{with(hd <> tl, mm, nx, world)}

# with the hashes the hub did not serve
def next.gone(gs: List<&2, String>, +mm: M.Manifest, +nx: Up.Next, +world: W.World, +known: Known) -> Next:
  match gs:
    case []:
      Ends{}
    case hd <> tl:
      Known{pool, +seen} = known
      +hs : List<&2, String> = hd <> tl
      next.found(taken(picked(pool, hs), deps.of(mm)), mm, nx, world, _u =>
        fresh(lookup(W.replies.of(nx, replies(world)), deps.of(mm), hs), seen))

# with the ledger the lock is made from
def next.read(led: M.Read, +nx: Up.Next, +world: W.World, +known: Known) -> Next:
  match led:
    case M.Bad{_why}:
      Ends{}
    case M.Good{+mm}:
      next.gone(gone(W.replies.of(nx, replies(world))), mm, nx, world, known)

# what a lock does first when it has nothing left to ask
def next(+world: W.World, +known: Known) -> Next:
  W.World{args, ledger, _listing, _replies, ups} = world
  +nx = W.next(args, ledger, ups)
  next.read(Up.next.model(nx), nx, world, known)

# the checkouts as git is asked for them
def asks(srcs: List<&2, M.Source>) -> List<&2, Up.Ask>:
  match srcs:
    case []:
      []
    case +hd <> tl:
      Up.Clone{M.source.url(hd), M.source.rev(hd)} <> asks(tl)

# the packages of the checkouts that were answered
def heard(srcs: List<&2, M.Source>, +us: List<&2, Up.Reply>) -> List<&2, Came>:
  match srcs:
    case []:
      []
    case +hd <> tl:
      +co = AP.co.heard(Up.heard(us, Up.Clone{M.source.url(hd), M.source.rev(hd)}))
      List.append(&2, Came, came(hd, AP.co.nar(co), AP.co.files(co)), heard(tl, us))

# what is known once these commits were looked in
def more(known: Known, +srcs: List<&2, M.Source>, +us: List<&2, Up.Reply>) -> Known:
  Known{pool, seen} = known
  Known{List.append(&2, Came, heard(srcs, us), pool), List.append(&2, M.Source, srcs, seen)}

# where a lock that would end goes: it ends, or it goes on with this World
type Moved is Data:
  Stays{}
  Moves{world: W.World, known: Known}

# once every commit there is to look in was. One that would be looked in again
# has nothing.
def moved(nx: Next, known: Known) -> Moved:
  match nx:
    case Ends{}:
      Stays{}
    case Search{_srcs}:
      Stays{}
    case Onward{world}:
      Moves{world, known}

# what a lock that ends this way does first. One that was made is left as it
# is.
def after(refused: Bool, +world: W.World, +known: Known) -> Next:
  match refused:
    case True{}:
      next(world, known)
    case False{}:
      Ends{}

# what a lock knows when it begins: the packages the lock being rewritten took
# along
def known(ds: List<&2, M.Dep>) -> Known:
  Known{held(ds), []}

# the packages there are to take
def known.pool(known: Known) -> List<&2, Came>:
  Known{pool, _seen} = known
  pool

# ---------------------------------------------------------------------------
# an upgrade that took a package along

# an upgrade's plan with the lock of the World it leaves: everything the
# upgrade writes around the lock is as it was
def upgraded.at(+nx: Up.Next, +now: Up.Next, +world: W.World) -> P.Plan:
  W.World{_args, _ledger, +listing, +replies, _ups} = world
  +js = W.judged.of(now, replies)
  P.made(nx, P.fetched(W.replies.of(now, replies)), js,
    P.decide(W.Inputs{Up.next.model(now), Up.next.stop(now), W.listing.of(now, listing), js}))

# the same over the World whose lock it is
def upgraded(+nx: Up.Next, +world: W.World) -> P.Plan:
  W.World{args, ledger, _listing, _replies, ups} = world
  upgraded.at(nx, W.next(args, ledger, ups), world)

# the same at a workspace root, which writes back every ledger it moved
def rejoined(got: U.Up, +back: U.Back, +now: W.World) -> P.Plan:
  U.Up{+w2, eds} = got
  W.World{args, ledger, _listing, _replies, ups} = w2
  +pl = upgraded(W.next(args, ledger, ups), now)
  U.edits.put(R.refuses(pl), eds, U.plan.back(pl, U.writes(back, P.ledger.next(w2))))

# what an upgrade does over a World, with the lock made on the World it leaves
def ended(back: U.Back, +world: W.World, +now: W.World) -> P.Plan:
  match back:
    case U.Alone{}:
      W.World{args, ledger, _listing, _replies, ups} = world
      upgraded(W.next(args, ledger, ups), now)
    case U.Back{+book, +spec, +fs, +lock}:
      rejoined(U.up.of(book, fs, lock, world), U.Back{book, spec, fs, lock}, now)

# what a lock is of: the World it goes round on, or an upgrade's, which went
# on as the plain lock of the World it leaves
type From is Data:
  Plain{}
  Upgraded{back: U.Back, world: W.World}

# what a lock is of once it goes on from this World with another: the upgrade
# it is, or, as a plain one, what it was of
def from(up: Bool, was: From, back: U.Back, world: W.World) -> From:
  match up:
    case True{}:
      Upgraded{back, world}
    case False{}:
      was

# the plan it ends on, `pl` the plan of the World it went round on
def plan.of(refused: Bool, from: From, +now: W.World, pl: P.Plan) -> P.Plan:
  match refused:
    case True{}:
      pl
    case False{}:
      match from:
        case Plain{}:
          pl
        case Upgraded{back, +world}:
          ended(back, world, now)
