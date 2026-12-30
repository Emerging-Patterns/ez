# A package that imports another package of its own repository brings it
# along. ez.toml records the package that was asked for, and ez.lock.toml
# records the other one beside it, as `[deps.<hash>]`, taken from the same
# repository at the same commit, so `ez fetch` and nix lay it as they do every
# git package.
#
# What comes along is every package of which all of this is so, and no other:
# a package of the lock imports it by its hash, the hub was asked for that
# hash and did not serve it, the ledger records no dependency with that hash,
# and it is a package of the commit of a git dependency of the ledger, the
# same url, revision and tag. A package of a commit is the one at its top or
# one in a directory whose ez.toml has a `[package] name`, walked from the
# entry its own ez.toml gives, and it goes by the hash of what was walked, or
# by one of the two hashes that a package pinned before its README, or its
# LICENSE files, were part of it still has. Its files are checked against that
# hash as every git package's are. A hash that none of them has is refused as
# it always was.
#
# The lock that is made is the plain lock of the ledger with those packages
# after its own dependencies, so each law about a plain lock is about this one
# too. A lock that lacks nothing is made as it was. The packages the lock
# being rewritten took along are taken again with nothing asked, for as long
# as a git dependency is still of their commit, and are left out once none is,
# so they move with the package that brought them. `ez doctor` checks the lock
# against that same ledger.
#
# `ez add` and `ez remove` write to ez.toml what they would have written, and
# `ez lock` writes nothing there. `ez lock --upgrade` begins with none of
# these packages, moves what it moves, and writes the ledgers and import lines
# it would have written, with the plain lock of the ledger it leaves.
#
# The laws are over what git and the hub answered. That the interpreters ask
# for the commits `Al.next` names, go on with the World it gives, and end once
# it ends is trusted in src/ez/app.bend.
#
# also rests on: laws/AddTakesOnePackage.bend,
# laws/WrittenLedgerReadsBack.bend, laws/StepRunsThePlan.bend
import Base
import ../src/add/package.bend as Pk
import ../src/doctor/plan.bend as DP
import ../src/doctor/world.bend as DW
import ../src/ledger/manifest.bend as M
import ../src/ledger/render.bend as Rend
import ../src/lock/along.bend as Al
import ../src/lock/asks.bend as Asks
import ../src/lock/book.bend as Book
import ../src/lock/heard.bend as H
import ../src/lock/lock.bend as L
import ../src/lock/plan.bend as P
import ../src/lock/up.bend as Up
import ../src/lock/world.bend as W
import ../src/pkg/pkg.bend as K
import ../src/relock/relock.bend as R
import ../src/remove/relock.bend as RR
import ../src/versions/said.bend as Said
import ../src/ws/relock.bend as Rel
import ../src/ws/rounds.bend as Rd
import ../src/ws/up.bend as U
import ../src/ws/workspace.bend as Ws
import ./defs/LedgerReadsBackPremise.bend as D1
import ./defs/SectionsGivenOnce.bend as D3

# ---------------------------------------------------------------------------
# law vocabulary: ez never calls these

# whether a dependency is recorded with this hash
def recorded(ds: List<&2, M.Dep>, +hash: String) -> Bool:
  match ds:
    case []:
      False{}
    case hd <> tl:
      rest = recorded(tl, hash)
      Bool.or(String.eq(M.dep.hash(hd), hash), rest)

# whether two sources are the same commit of the same repository, at the same
# tag
def one.commit(one: M.Source, other: M.Source) -> Bool:
  match one other:
    case M.Git{url, rev, tag, _root, _nar, _vend} M.Git{ourl, orev, otag, _oroot, _onar, _ovend}:
      Bool.and(String.eq(url, ourl), Bool.and(String.eq(rev, orev), String.eq(tag, otag)))
    case _ _:
      False{}

# whether a dependency is of the commit of a source
def has.commit(ds: List<&2, M.Dep>, +src: M.Source) -> Bool:
  match ds:
    case []:
      False{}
    case hd <> tl:
      rest = has.commit(tl, src)
      Bool.or(one.commit(M.source.dep(hd), src), rest)

# whether each of some dependencies is of the commit of one of a ledger's
def all.of.commits(xs: List<&2, M.Dep>, +ds: List<&2, M.Dep>) -> Bool:
  match xs:
    case []:
      True{}
    case hd <> tl:
      rest = all.of.commits(tl, ds)
      Bool.and(has.commit(ds, M.source.dep(hd)), rest)

# whether a ledger records none of them
def all.new(xs: List<&2, M.Dep>, +ds: List<&2, M.Dep>) -> Bool:
  match xs:
    case []:
      True{}
    case hd <> tl:
      rest = all.new(tl, ds)
      Bool.and(Bool.not(recorded(ds, M.dep.hash(hd))), rest)

# whether no two have one hash
def all.once(xs: List<&2, M.Dep>) -> Bool:
  match xs:
    case []:
      True{}
    case hd <> +tl:
      rest = all.once(tl)
      Bool.and(Bool.not(recorded(tl, M.dep.hash(hd))), rest)

# whether each has one of these hashes
def all.among(xs: List<&2, M.Dep>, +gs: List<&2, String>) -> Bool:
  match xs:
    case []:
      True{}
    case hd <> tl:
      rest = all.among(tl, gs)
      Bool.and(L.seen.holds(gs, M.dep.hash(hd)), rest)

# whether an answer says the hub does not serve this package
def is.unserved(ask: W.Ask, answer: W.Answer, +hash: String) -> Bool:
  match ask answer:
    case W.Pkg{had, L.Hub{}, _hub} W.Miss{_why}:
      String.eq(had, hash)
    case _ _:
      False{}

# whether one of the answers does
def unserved(rs: List<&2, W.Reply>, +hash: String) -> Bool:
  match rs:
    case []:
      False{}
    case W.Reply{ask, answer} <> tl:
      rest = unserved(tl, hash)
      Bool.or(is.unserved(ask, answer, hash), rest)

# whether one of some sources is this commit
def has.source(srcs: List<&2, M.Source>, +src: M.Source) -> Bool:
  match srcs:
    case []:
      False{}
    case hd <> tl:
      rest = has.source(tl, src)
      Bool.or(one.commit(hd, src), rest)

# whether each of some sources is the commit of one of a ledger's dependencies
def all.sources(srcs: List<&2, M.Source>, +ds: List<&2, M.Dep>) -> Bool:
  match srcs:
    case []:
      True{}
    case hd <> tl:
      rest = all.sources(tl, ds)
      Bool.and(has.commit(ds, hd), rest)

# the commits a lock looked in so far
def looked.in(known: Al.Known) -> List<&2, M.Source>:
  Al.Known{_pool, seen} = known
  seen

# whether a dependency goes by its own hash
def by.hash(dep: M.Dep) -> Bool:
  M.Dep{name, hash, _entry, _src} = dep
  String.eq(name, hash)

# whether a package that was walked goes by this hash: it is the one of the
# files walked, or of those files without the README, or without that and the
# LICENSE files
def goes.by(+hash: String, +sums: List<&2, K.Item>, +want: String) -> Bool:
  Bool.or(String.eq(hash, want), Bool.or(String.eq(K.hash_of(K.readmeless(sums)), want),
    String.eq(K.hash_of(K.bare(K.readmeless(sums))), want)))

# whether a dependency is the package a walk made
def is.walked(walk: K.Walked, +want: String, +root: String) -> Bool:
  match walk:
    case K.Walked{hash, at, _files, sums}:
      Bool.and(String.eq(at, root), goes.by(hash, sums, want))
    case K.Asks{_at}:
      False{}
    case K.Refused{_why}:
      False{}

# whether a dependency is the package these files hold at its entry, taken
# from this commit
def is.package(+dep: M.Dep, +src: M.Source, +fs: List<&2, K.Source>) -> Bool:
  Bool.and(is.walked(K.of(M.dep.entry(dep), fs), M.dep.hash(dep), M.source.root(M.source.dep(dep))),
    Bool.and(by.hash(dep), one.commit(src, M.source.dep(dep))))

# whether each of some dependencies is
def all.packages(xs: List<&2, M.Dep>, +src: M.Source, +fs: List<&2, K.Source>) -> Bool:
  match xs:
    case []:
      True{}
    case +hd <> tl:
      rest = all.packages(tl, src, fs)
      Bool.and(is.package(hd, src, fs), rest)

# the ledger a World's lock is made from
def ledger.read(got: Maybe<&2, Book.Book>) -> M.Read:
  match got:
    case None{}:
      M.Bad{""}
    case Some{book}:
      Book.read(book)

# the ledger `ez doctor` and `ez lock` make their lock from
def ledger.of(world: W.World) -> Maybe<&2, Book.Book>:
  W.World{_args, ledger, _listing, _replies, _ups} = world
  ledger

# ---------------------------------------------------------------------------
# which packages come along

# LAW: only packages of the commit of a dependency
law of_a_dependencys_commit:
  for pool: List<&2, Al.Came>
  for +ds: List<&2, M.Dep>
  {all.of.commits(Al.deps(Al.taken(pool, ds)), ds) == True{} : Bool}

# LAW: none the ledger records
law none_recorded_twice:
  for pool: List<&2, Al.Came>
  for +ds: List<&2, M.Dep>
  {all.new(Al.deps(Al.taken(pool, ds)), ds) == True{} : Bool}

# LAW: each once
law each_once:
  for pool: List<&2, Al.Came>
  for +ds: List<&2, M.Dep>
  {all.once(Al.deps(Al.taken(pool, ds))) == True{} : Bool}

# LAW: only packages that are missing
law only_the_missing:
  for pool: List<&2, Al.Came>
  for +gs: List<&2, String>
  for +ds: List<&2, M.Dep>
  {all.among(Al.deps(Al.taken(Al.picked(pool, gs), ds)), gs) == True{} : Bool}

# LAW: and every missing one there is: of the packages a commit has, one with
# a missing hash comes along when a dependency is of its commit and none
# records it
law every_missing_one:
  for xs: List<&2, Al.Came>
  for +dep: M.Dep
  for +laid: List<&2, Up.Laid>
  for +ys: List<&2, Al.Came>
  for +gs: List<&2, String>
  for +ds: List<&2, M.Dep>
  for +missing: {L.seen.holds(gs, M.dep.hash(dep)) == True{} : Bool}
  for +new: {recorded(ds, M.dep.hash(dep)) == False{} : Bool}
  for +commit: {has.commit(ds, M.source.dep(dep)) == True{} : Bool}
  {recorded(Al.deps(Al.taken(Al.picked(List.append(&2, Al.Came, xs, Al.Came{dep, laid} <> ys), gs), ds)),
    M.dep.hash(dep)) == True{} : Bool}

# LAW: what is missing is what the hub was asked for and did not serve
law missing_is_unserved:
  for rs: List<&2, W.Reply>
  for +hash: String
  {L.seen.holds(Al.gone(rs), hash) == unserved(rs, hash) : Bool}

# LAW: a dependency whose package imports a missing hash has its commit looked
# in for it
law importers_commit_searched:
  for xs: List<&2, W.Reply>
  for +hash: String
  for +src: L.Src
  for +hub: String
  for +how: W.How
  for +manifest: String
  for +ss: List<&2, String>
  for +ys: List<&2, W.Reply>
  for +as: List<&2, M.Dep>
  for +dep: M.Dep
  for +bs: List<&2, M.Dep>
  for +gs: List<&2, String>
  for +first: {recorded(as, hash) == False{} : Bool}
  for +its: {String.eq(M.dep.hash(dep), hash) == True{} : Bool}
  for +git: {M.source.is_git(M.source.dep(dep)) == True{} : Bool}
  for +want: String
  for +imports: {L.seen.holds(L.kids(ss), want) == True{} : Bool}
  for +missing: {L.seen.holds(gs, want) == True{} : Bool}
  {has.source(Al.lookup(List.append(&2, W.Reply, xs, W.Reply{W.Pkg{hash, src, hub}, W.Got{how, manifest, ss}} <> ys),
    List.append(&2, M.Dep, as, dep <> bs), gs), M.source.dep(dep)) == True{} : Bool}

# LAW: unless it was already
law new_commits_searched:
  for srcs: List<&2, M.Source>
  for +seen: List<&2, M.Source>
  for +src: M.Source
  for +asked: {has.source(srcs, src) == True{} : Bool}
  for +new: {has.source(seen, src) == False{} : Bool}
  {has.source(Al.fresh(srcs, seen), src) == True{} : Bool}

# LAW: and no other commit is
law only_dependencies_searched:
  for rs: List<&2, W.Reply>
  for +ds: List<&2, M.Dep>
  for +gs: List<&2, String>
  {all.sources(Al.lookup(rs, ds, gs), ds) == True{} : Bool}

# LAW: none is looked in twice
law none_searched_twice:
  for srcs: List<&2, M.Source>
  for +seen: List<&2, M.Source>
  for +src: M.Source
  for +asked: {has.source(Al.fresh(srcs, seen), src) == True{} : Bool}
  {has.source(seen, src) == False{} : Bool}

# LAW: once it was, it is one that was looked in
law searched_is_looked_in:
  for +pool: List<&2, Al.Came>
  for +seen: List<&2, M.Source>
  for +srcs: List<&2, M.Source>
  for +us: List<&2, Up.Reply>
  for +src: M.Source
  {has.source(looked.in(Al.more(Al.Known{pool, seen}, srcs, us)), src)
    == Bool.or(has.source(srcs, src), has.source(seen, src)) : Bool}

# LAW: git is asked for the checkout of each commit
law searched_is_asked:
  for xs: List<&2, M.Source>
  for +url: String
  for +rev: String
  for +tag: String
  for +root: String
  for +nar: String
  for +vend: Bool
  for +ys: List<&2, M.Source>
  {Al.asks(List.append(&2, M.Source, xs, M.Git{url, rev, tag, root, nar, vend} <> ys))
    == List.append(&2, Up.Ask, Al.asks(xs), Up.Clone{url, rev} <> Al.asks(ys)) : List<&2, Up.Ask>}

# LAW: and every package it holds is there to take
law searched_is_known:
  for +pool: List<&2, Al.Came>
  for +seen: List<&2, M.Source>
  for +xs: List<&2, M.Source>
  for +src: M.Source
  for +ys: List<&2, M.Source>
  for +us: List<&2, Up.Reply>
  for +nar: String
  for +fs: List<&2, K.Source>
  for +hash: String
  for said: {Up.heard(us, Up.Clone{M.source.url(src), M.source.rev(src)}) == Up.Heard{Up.Cloned{nar, fs}} : Up.Heard}
  for +there: {recorded(Al.deps(Al.came(src, nar, fs)), hash) == True{} : Bool}
  {recorded(Al.deps(Al.known.pool(Al.more(Al.Known{pool, seen}, List.append(&2, M.Source, xs, src <> ys), us))), hash)
    == True{} : Bool}

# LAW: with those that were
law known_stays:
  for +pool: List<&2, Al.Came>
  for +seen: List<&2, M.Source>
  for +srcs: List<&2, M.Source>
  for +us: List<&2, Up.Reply>
  for +hash: String
  for +there: {recorded(Al.deps(pool), hash) == True{} : Bool}
  {recorded(Al.deps(Al.known.pool(Al.more(Al.Known{pool, seen}, srcs, us))), hash) == True{} : Bool}

# LAW: a package of a commit is one its files hold at an entry, and goes by
# its hash
law package_is_walked:
  for +url: String
  for +rev: String
  for +tag: String
  for +root: String
  for +nar: String
  for +vend: Bool
  for +got: String
  for +fs: List<&2, K.Source>
  {all.packages(Al.deps(Al.came(M.Git{url, rev, tag, root, nar, vend}, got, fs)),
    M.Git{url, rev, tag, root, nar, vend}, fs) == True{} : Bool}

# LAW: the one at the top of the commit is found
law top_package_found:
  for +src: M.Source
  for +got: String
  for +fs: List<&2, K.Source>
  for +hash: String
  for +root: String
  for +files: List<&2, K.Source>
  for +sums: List<&2, K.Item>
  for walked: {K.of(Al.entry(fs, []), fs) == K.Walked{hash, root, files, sums} : K.Walked}
  {recorded(Al.deps(Al.came(src, got, fs)), hash) == True{} : Bool}

# LAW: and so is every one in a directory
law nested_package_found:
  for +src: M.Source
  for +got: String
  for +fs: List<&2, K.Source>
  for +as: List<&2, Ws.Ledger>
  for +own: Ws.Ledger
  for +bs: List<&2, Ws.Ledger>
  for nested: {List.append(&2, Ws.Ledger, as, own <> bs) == Pk.nested(fs) : List<&2, Ws.Ledger>}
  for +hash: String
  for +root: String
  for +files: List<&2, K.Source>
  for +sums: List<&2, K.Item>
  for walked: {K.of(Al.entry(fs, Ws.ledger.dir(own)), fs) == K.Walked{hash, root, files, sums} : K.Walked}
  {recorded(Al.deps(Al.came(src, got, fs)), hash) == True{} : Bool}

# ---------------------------------------------------------------------------
# the lock that is made

# LAW: it goes on with the ledger's own dependencies, and what comes along
# after them, and nothing else of the ledger is touched
law ledger_then_along:
  for +name: String
  for +entry: String
  for +bin: String
  for +hub: String
  for +pubas: String
  for +pubver: String
  for +ds: List<&2, M.Dep>
  for +ts: List<&2, M.Cli>
  for +cs: List<&2, Al.Came>
  {Al.joined(M.Manifest{name, entry, bin, hub, pubas, pubver, ds, ts}, cs)
    == M.Manifest{name, entry, bin, hub, pubas, pubver, List.append(&2, M.Dep, ds, Al.deps(cs)), ts} : M.Manifest}

# LAW: the World it goes on with is a plain lock's, which reads that ledger
law goes_on_plain:
  for +cs: List<&2, Al.Came>
  for +mm: M.Manifest
  for +nx: Up.Next
  for +world: W.World
  for +fit: {Rend.renderable(Al.joined(mm, cs)) == True{} : Bool}
  for +once: {D3.once(M.Good{Al.joined(mm, cs)}) == True{} : Bool}
  for back: D1.ReadsBack(Asks.ledger([], Al.joined(mm, cs)))
  {ledger.read(ledger.of(Al.with(cs, mm, nx, world))) == M.Good{Al.joined(mm, cs)} : M.Read}

# LAW: and is no upgrade
law goes_on_no_upgrade:
  for +cs: List<&2, Al.Came>
  for +mm: M.Manifest
  for +nx: Up.Next
  for +world: W.World
  {W.args.upgrade(Al.with(cs, mm, nx, world)) == False{} : Bool}

# LAW: a lock goes on with it once a package was found
law found_goes_on:
  for +hd: Al.Came
  for +tl: List<&2, Al.Came>
  for +mm: M.Manifest
  for +nx: Up.Next
  for +world: W.World
  for srcs: Unit -> List<&2, M.Source>
  {Al.next.found(hd <> tl, mm, nx, world, srcs) == Al.Onward{Al.with(hd <> tl, mm, nx, world)} : Al.Next}

# LAW: until then it looks in the commits there are
law none_found_searches:
  for +mm: M.Manifest
  for +nx: Up.Next
  for +world: W.World
  for +src: M.Source
  for +tl: List<&2, M.Source>
  {Al.next.found([], mm, nx, world, _u => src <> tl) == Al.Search{src <> tl} : Al.Next}

# LAW: and ends when none is left, on the refusal it had
law nowhere_left_ends:
  for +mm: M.Manifest
  for +nx: Up.Next
  for +world: W.World
  {Al.next.found([], mm, nx, world, _u => []) == Al.Ends{} : Al.Next}

# LAW: a lock that goes on does with that World
law onward_moves:
  for +world: W.World
  for +known: Al.Known
  {Al.moved(Al.Onward{world}, known) == Al.Moves{world, known} : Al.Moved}

# LAW: and one that ends stays with the plan it has
law end_stays:
  for +known: Al.Known
  {Al.moved(Al.Ends{}, known) == Al.Stays{} : Al.Moved}

# LAW: a lock with nothing missing ends, with no commit to look in
law nothing_missing_ends:
  for +args: W.Args
  for +ledger: Maybe<&2, Book.Book>
  for +listing: W.Listing
  for +rs: List<&2, W.Reply>
  for +ups: List<&2, Up.Reply>
  for +known: Al.Known
  for none: {Al.gone(W.replies.of(W.next(args, ledger, ups), rs)) == [] : List<&2, String>}
  {Al.next(W.World{args, ledger, listing, rs, ups}, known) == Al.Ends{} : Al.Next}

# LAW: and so does one that was made
law made_ends:
  for +world: W.World
  for +known: Al.Known
  {Al.after(False{}, world, known) == Al.Ends{} : Al.Next}

# LAW: where a lock that took nothing along runs the plan it always did
law lock_as_it_was:
  for +held: Maybe<&2, H.Held>
  for +back: U.Back
  for +world: W.World
  for +pl: P.Plan
  {Said.ended(Al.Plain{}, held, back, world, pl) == Said.locked(held, back, world, pl) : P.Plan}

# ---------------------------------------------------------------------------
# the lock that is rewritten

# LAW: a lock begins with the packages the one being rewritten took along to
# take, and has looked in no commit
law begins_with_held:
  for +ds: List<&2, M.Dep>
  {Al.known(ds) == Al.Known{Al.held(ds), []} : Al.Known}

# LAW: a package it took along is taken again while a dependency is of its
# commit and none records it
law taken_again:
  for xs: List<&2, M.Dep>
  for +dep: M.Dep
  for +ys: List<&2, M.Dep>
  for +ds: List<&2, M.Dep>
  for +named: {by.hash(dep) == True{} : Bool}
  for +new: {recorded(ds, M.dep.hash(dep)) == False{} : Bool}
  for +commit: {has.commit(ds, M.source.dep(dep)) == True{} : Bool}
  {recorded(Al.deps(Al.taken(Al.held(List.append(&2, M.Dep, xs, dep <> ys)), ds)), M.dep.hash(dep)) == True{}
    : Bool}

# LAW: a lock begins with the ledger's own dependencies and those after them
law begins_with_those:
  for +was: Book.Book
  for +mm: M.Manifest
  for +pool: List<&2, Al.Came>
  for +hd: Al.Came
  for +tl: List<&2, Al.Came>
  for +read: {Book.read(was) == M.Good{mm} : M.Read}
  for +some: {Al.taken(pool, Al.deps.of(mm)) == hd <> tl : List<&2, Al.Came>}
  for +fit: {Rend.renderable(Al.joined(mm, hd <> tl)) == True{} : Bool}
  for +once: {D3.once(M.Good{Al.joined(mm, hd <> tl)}) == True{} : Bool}
  for back: D1.ReadsBack(Asks.ledger([], Al.joined(mm, hd <> tl)))
  {ledger.read(Al.ledger(Some{was}, pool)) == M.Good{Al.joined(mm, hd <> tl)} : M.Read}

# LAW: and with the ledger as it is when there are none
law begins_as_it_is:
  for +was: Book.Book
  for +mm: M.Manifest
  for +pool: List<&2, Al.Came>
  for +read: {Book.read(was) == M.Good{mm} : M.Read}
  for none: {Al.taken(pool, Al.deps.of(mm)) == [] : List<&2, Al.Came>}
  {Al.ledger(Some{was}, pool) == Some{was} : Maybe<&2, Book.Book>}

# LAW: so does one whose ledger does not read
law unread_as_it_is:
  for +was: Book.Book
  for +why: String
  for +pool: List<&2, Al.Came>
  for read: {Book.read(was) == M.Bad{why} : M.Read}
  {Al.ledger(Some{was}, pool) == Some{was} : Maybe<&2, Book.Book>}

# LAW: and an upgrade
law upgrade_begins_as_it_is:
  for +world: W.World
  for +pool: List<&2, Al.Came>
  for up: {W.args.upgrade(world) == True{} : Bool}
  {Al.begin(world, pool) == world : W.World}

# LAW: `ez doctor` checks a lock against the ledger `ez lock` begins with
law doctor_reads_the_same:
  for +ledger: Maybe<&2, Book.Book>
  for +lock: String
  for +listing: W.Listing
  for +rs: List<&2, DW.Reply>
  for +ps: List<&2, W.Reply>
  {ledger.of(DP.relock.all(ledger, Some{lock}, listing, rs))
    == ledger.of(Al.begin(W.World{W.Args{False{}, "", ""}, ledger, listing, ps, []}, Al.held.text(lock)))
    : Maybe<&2, Book.Book>}

# ---------------------------------------------------------------------------
# what else is written

# LAW: an add whose package brought another along writes its own edits
law add_edits_kept:
  for +edit: P.Plan
  for +moves: List<&2, P.Effect>
  for +hash: String
  for +back: U.Back
  for +was: W.World
  for +world: W.World
  {Rd.at.onto(Rd.Locking{edit, moves, hash, Rel.Lock{back, was}}, world)
    == Rd.Locking{edit, moves, hash, Rel.Lock{back, world}} : Rd.At}

# LAW: and so does a remove
law remove_edits_kept:
  for +edit: P.Plan
  for +back: U.Back
  for +was: W.World
  for +world: W.World
  {Rd.left.onto(Rd.Relocking{edit, Rel.Lock{back, was}}, world) == Rd.Relocking{edit, Rel.Lock{back, world}}
    : Rd.Left}

# LAW: an add's lock goes on with the World it is given
law round_goes_on:
  for +edit: P.Plan
  for +moves: List<&2, P.Effect>
  for +hash: String
  for +back: U.Back
  for +was: W.World
  for +now: W.World
  {Rd.at.reads(Rd.at.onto(Rd.Locking{edit, moves, hash, Rel.Lock{back, was}}, now)) == Some{now} : Maybe<&2, W.World>}

# LAW: and begins as `ez lock` does
law round_begins:
  for +edit: P.Plan
  for +moves: List<&2, P.Effect>
  for +hash: String
  for +back: U.Back
  for +was: W.World
  for +pool: List<&2, Al.Came>
  {Rd.at.reads(Rd.at.along(Rd.Locking{edit, moves, hash, Rel.Lock{back, was}}, pool)) == Some{Al.begin(was, pool)}
    : Maybe<&2, W.World>}

# LAW: a remove's rounds are the steps the laws about `ez remove` are stated over
law remove_round_is_step:
  for +ws: Rel.Ws
  for +world: RR.World
  for +rs: List<&2, W.Reply>
  {Rd.left.round(ws, Rd.left.more(Rd.left(ws, world), rs)) == Rel.remove.next(ws, RR.more(world, rs)) : RR.Next}

# LAW: an upgrade that goes on ends as one
law upgrade_ends_as_one:
  for +was: Al.From
  for +back: U.Back
  for +world: W.World
  for +now: W.World
  for +pl: P.Plan
  {Al.plan.of(False{}, Al.from(True{}, was, back, world), now, pl) == Al.ended(back, world, now) : P.Plan}

# LAW: however often it goes on after that
law upgrade_stays_one:
  for +was: Al.From
  for +back: U.Back
  for +world: W.World
  {Al.from(False{}, was, back, world) == was : Al.From}

# LAW: it writes the plain lock of the World it goes on with
law upgrade_writes_plain_lock:
  for +back: U.Back
  for +world: W.World
  for +now: W.World
  {P.put.plan(Al.ended(back, world, now), P.lockfile()) == P.put.plan(P.plan(now), P.lockfile()) : P.Wrote}

# LAW: everywhere else it writes what it does when nothing comes along,
# whatever the lock says
law upgrade_writes_the_rest:
  for +args: W.Args
  for +ledger: Maybe<&2, Book.Book>
  for +listing: W.Listing
  for +rs: List<&2, W.Reply>
  for +ups: List<&2, Up.Reply>
  for +now: W.World
  for +said: String
  for +cs: List<&2, String>
  for +js: List<&2, W.Judged>
  for made: {R.refuses(P.plan(now)) == False{} : Bool}
  for +at: String
  for +other: {String.eq(P.lockfile(), at) == False{} : Bool}
  {P.put.plan(Al.ended(U.Alone{}, W.World{args, ledger, listing, rs, ups}, now), at)
    == P.put.plan(P.made(W.next(args, ledger, ups), cs, js, P.Doc{said}), at) : P.Wrote}

# LAW: and nothing at all when that lock is refused
law upgrade_refused_writes_nothing:
  for +from: Al.From
  for +now: W.World
  for +pl: P.Plan
  {Al.plan.of(True{}, from, now, pl) == pl : P.Plan}
