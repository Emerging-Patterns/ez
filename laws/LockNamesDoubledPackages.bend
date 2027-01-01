# When the program of a project holds more than one version of a hub package,
# ez names every one of its versions and everything that imports each, and
# names nothing else. A version is a `<name>@<version>` the lock resolves, or
# one ez.toml records for a dependency that is only imported by its hash, and
# two are versions of one package when what is before the `@` is the same and
# they are not the same package. The program is what the project's own sources
# import, by hash or by name, and what those packages import in their turn. A
# package only a tool of ez.toml imports is not in it, since a tool is a
# program of its own. A package with no name in either file is never guessed
# to be a version of another. When a package of the program was not read, as
# when BEND_LIB lacks one `ez doctor` looks for, ez names nothing.
# In a workspace the project is every member, so what a member's files import
# is said to be imported by the project.
#
# The note also says how to have one version, when something is known to help.
# When it tells the project to import a version it does not, one its packages
# import, nothing but the project imports any other.
#
# `ez doctor` names every such package, every time. `ez lock`, `ez add` and
# `ez remove` name exactly those the project can move, when they write a lock
# that is not the one that was there, and a lock written as it was, or not
# written, says nothing. The project can move a package when a command stands
# in what the note says would leave one version: `ez add` for a version it
# imports itself, or `ez lock --upgrade --package` for a dependency of ez.toml
# that imports one that is behind. It cannot when ez.toml records two versions
# or it imports two itself, which is somebody's choice, nor when only packages
# ez.toml does not name are behind.
#
# After it the same commands say the note of
# laws/LockNamesPackagesOfTwoCommits.bend, in the same places: `ez doctor` all
# of it, and the others what the project can move.
#
# It is a note: the command's plan runs as it is, with the note said after it,
# so every file is written as it would be and the command ends as it would.
# Where the lines go and what they say is wording and no guarantee.
#
# The laws are over the lock's names, the sources and the answers the lock was
# made from. That every package of the program was read is what
# laws/LockHoldsEveryImport.bend has of a lock that was made, and is a premise
# here. That the interpreter runs the plan `versions/said.bend` gives it, and
# reads the lock that was there, is trusted in src/ez/app.bend.
#
# also rests on: laws/LockHoldsEveryImport.bend
import Base
import ../src/ez/named.bend as Named
import ../src/ledger/manifest.bend as M
import ../src/doctor/world.bend as DW
import ../src/lock/book.bend as Book
import ../src/lock/up.bend as LU
import ../src/tree/plan.bend as TP
import ../src/doctor/kept.bend as Kept
import ../src/lock/heard.bend as H
import ../src/lock/lock.bend as L
import ../src/lock/plan.bend as P
import ../src/lock/world.bend as W
import ../src/relock/relock.bend as R
import ../src/ws/relock.bend as Rel
import ../src/ws/rounds.bend as Rd
import ../src/ws/up.bend as U
import ../src/versions/beside.bend as B
import ../src/versions/versions.bend as V
import ../src/versions/said.bend as Said
import ./LockHoldsEveryImport.bend as Held

# ---------------------------------------------------------------------------
# law vocabulary; ez never calls these

# whether a list of names has this one, for this package
def named(ns: List<&2, L.Name>, +nv: String, +hash: String) -> Bool:
  match ns:
    case []:
      False{}
    case L.Name{+on, +oh} <> t:
      Bool.or(Bool.and(String.eq(on, nv), String.eq(oh, hash)), named(t, nv, hash))

# whether the name is among the versions ez names
def shown(vs: List<&2, V.Version>, +nv: String, +hash: String) -> Bool:
  match vs:
    case []:
      False{}
    case V.Version{L.Name{+on, +oh}, _own, _by} <> t:
      Bool.or(Bool.and(String.eq(on, nv), String.eq(oh, hash)), shown(t, nv, hash))

# whether a list of names has another version of this one's package, among
# these packages
def another(ns: List<&2, L.Name>, +rs: List<&2, String>, +nv: String, +hash: String) -> Bool:
  match ns:
    case []:
      False{}
    case L.Name{+on, +oh} <> t:
      Bool.or(Bool.and(L.seen.holds(rs, oh),
        Bool.and(String.eq(Named.hub.part(on), Named.hub.part(nv)), Bool.not(String.eq(oh, hash)))),
        another(t, rs, nv, hash))

# whether two answers are the same
def same(left: Bool, +right: Bool) -> Bool:
  Bool.pick(Bool, left, right, Bool.not(right))

# whether every version ez names under this hash is said to be imported by a
# package exactly when `does`
def brought(vs: List<&2, V.Version>, +hash: String, +pack: String, +does: Bool) -> Bool:
  match vs:
    case []:
      True{}
    case V.Version{L.Name{_on, +oh}, _own, by} <> t:
      Bool.and(Bool.or(Bool.not(String.eq(oh, hash)), same(L.seen.holds(by, pack), does)),
        brought(t, hash, pack, does))

# and by the project itself
def brought.own(vs: List<&2, V.Version>, +hash: String, +does: Bool) -> Bool:
  match vs:
    case []:
      True{}
    case V.Version{L.Name{_on, +oh}, own, _by} <> t:
      Bool.and(Bool.or(Bool.not(String.eq(oh, hash)), same(own, does)), brought.own(t, hash, does))

# whether a list of packages holds every one of some others
def holds.all(+all: List<&2, String>, xs: List<&2, String>) -> Bool:
  match xs:
    case []:
      True{}
    case +h <> t:
      Bool.and(L.seen.holds(all, h), holds.all(all, t))

# whether it holds everything some packages import
def holds.imports(
  +all: List<&2, String>,
  +ns: List<&2, L.Name>,
  +js: List<&2, W.Judged>,
  ps: List<&2, String>
) -> Bool:
  match ps:
    case []:
      True{}
    case +h <> t:
      Bool.and(holds.all(all, Held.imported(ns, js, h)), holds.imports(all, ns, js, t))

# whether every version but this one is imported by the project and nothing
# else
def rest.own(vs: List<&2, V.Version>, +nv: String) -> Bool:
  match vs:
    case []:
      True{}
    case +h <> t:
      Bool.and(Bool.or(String.eq(V.nv(h), nv), V.is_alone(h)), rest.own(t, nv))

# whether some names have this one
def recorded(ns: List<&2, L.Name>, +nv: String) -> Bool:
  match ns:
    case []:
      False{}
    case L.Name{one, _hash} <> t:
      Bool.or(String.eq(one, nv), recorded(t, nv))

# whether a list has a package of this name
def has(ds: List<&2, V.Double>, +name: String) -> Bool:
  match ds:
    case []:
      False{}
    case V.Double{one, _vs, _ways} <> t:
      Bool.or(String.eq(one, name), has(t, name))

# whether it has one of this name that the project can move
def has.movable(ds: List<&2, V.Double>, +name: String) -> Bool:
  match ds:
    case []:
      False{}
    case V.Double{+one, +vs, +ways} <> t:
      Bool.or(Bool.and(String.eq(one, name), V.is_movable(V.Double{one, vs, ways})), has.movable(t, name))

# whether some versions have one of the package of this name
def has.version(vs: List<&2, V.Version>, +name: String) -> Bool:
  match vs:
    case []:
      False{}
    case h <> t:
      Bool.or(String.eq(Named.hub.part(V.nv(h)), name), has.version(t, name))

# whether one of some packages is a dependency of ez.toml that
# `ez lock --upgrade --package` may still move
def some.dependency(hs: List<&2, String>, +ds: List<&2, M.Dep>, +upgrade: Maybe<&2, String>) -> Bool:
  match hs:
    case []:
      False{}
    case h <> t:
      Bool.or(Bool.not(String.is_empty(V.upgrade.key(ds, h, upgrade))), some.dependency(t, ds, upgrade))

# whether the project can move a package, from the versions of it the project
# imports: with none, when such a dependency is behind; with one that ez.toml
# records, then too, and when that one is not the newest or `turn`, the one
# the rest of the program imports, is another; and never with more
def can.move(
  mine: List<&2, String>,
  +turn: String,
  +newest: String,
  dependency: Bool,
  +led: M.Read
) -> Bool:
  match mine:
    case []:
      dependency
    case +one <> more:
      match more:
        case []:
          Bool.and(Bool.not(String.is_empty(L.name.find(L.ledger.names(led), one))),
            Bool.or(Bool.or(Bool.not(String.eq(one, newest)),
              Bool.not(Bool.or(String.is_empty(turn), String.eq(turn, newest)))), dependency))
        case _ <> _:
          False{}

# ---------------------------------------------------------------------------
# the names that count

# LAW: every name of the lock does
law lock_names_known:
  for more: List<&2, L.Name>
  for +ns: List<&2, L.Name>
  for +nv: String
  for +hash: String
  for +locked: {named(ns, nv, hash) == True{} : Bool}
  {named(V.known(more, ns), nv, hash) == True{} : Bool}

# LAW: a package ez.toml records by a name has one
law ledger_packages_known:
  for more: List<&2, L.Name>
  for +ns: List<&2, L.Name>
  for +nv: String
  for +hash: String
  for recorded: {named(more, nv, hash) == True{} : Bool}
  {V.is_named(V.known(more, ns), hash) == True{} : Bool}

# LAW: and no name counts that is in neither
law no_other_names_known:
  for more: List<&2, L.Name>
  for +ns: List<&2, L.Name>
  for +nv: String
  for +hash: String
  for counts: {named(V.known(more, ns), nv, hash) == True{} : Bool}
  {Bool.or(named(more, nv, hash), named(ns, nv, hash)) == True{} : Bool}

# ---------------------------------------------------------------------------
# what is named

# LAW: a package the program holds at two versions has the first named, and,
# since either can be the first, both
law doubled_package_named:
  for +ns: List<&2, L.Name>
  for +fs: List<&2, W.Source>
  for +js: List<&2, W.Judged>
  for +an: String
  for +ah: String
  for +bn: String
  for +bh: String
  for +all_read: {P.walk.why(V.walked(ns, fs, js)) == "" : String}
  for +a_locked: {named(ns, an, ah) == True{} : Bool}
  for +b_locked: {named(ns, bn, bh) == True{} : Bool}
  for +a_there: {L.seen.holds(V.reached(ns, fs, js), ah) == True{} : Bool}
  for +b_there: {L.seen.holds(V.reached(ns, fs, js), bh) == True{} : Bool}
  for +one_name: {String.eq(Named.hub.part(an), Named.hub.part(bn)) == True{} : Bool}
  for +two_packages: {String.eq(ah, bh) == False{} : Bool}
  {shown(V.versions(ns, fs, _u => js), an, ah) == True{} : Bool}

# LAW: and nothing is named but a name of the lock, for a package of the
# program, that holds another version of it
law only_doubled_named:
  for +ns: List<&2, L.Name>
  for +fs: List<&2, W.Source>
  for +js: List<&2, W.Judged>
  for +nv: String
  for +hash: String
  for +is_shown: {shown(V.versions(ns, fs, _u => js), nv, hash) == True{} : Bool}
  {Bool.and(named(ns, nv, hash), Bool.and(L.seen.holds(V.reached(ns, fs, js), hash),
    another(ns, V.reached(ns, fs, js), nv, hash))) == True{} : Bool}

# LAW: nothing is named when a package the program came to was not read, as
# when `ez doctor` finds BEND_LIB without it, since what imports what is then
# known in part
law unread_program_quiet:
  for +ns: List<&2, L.Name>
  for +fs: List<&2, W.Source>
  for +js: List<&2, W.Judged>
  for +unread: {String.is_empty(P.walk.why(V.walked(ns, fs, js))) == False{} : Bool}
  {V.versions(ns, fs, _u => js) == [] : List<&2, V.Version>}

# LAW: a version is said to be imported by a package exactly when the package
# is in the program and one of its files imports it
law importers_named:
  for +ns: List<&2, L.Name>
  for +fs: List<&2, W.Source>
  for +js: List<&2, W.Judged>
  for +hash: String
  for +pack: String
  {brought(V.versions(ns, fs, _u => js), hash, pack,
    Bool.and(L.seen.holds(V.reached(ns, fs, js), pack), L.seen.holds(Held.imported(ns, js, pack), hash)))
    == True{} : Bool}

# LAW: and by the project exactly when one of its own sources does
law project_named:
  for +ns: List<&2, L.Name>
  for +fs: List<&2, W.Source>
  for +js: List<&2, W.Judged>
  for +hash: String
  {brought.own(V.versions(ns, fs, _u => js), hash, L.seen.holds(V.own(fs, ns), hash)) == True{} : Bool}

# ---------------------------------------------------------------------------
# the program

# LAW: the program holds what the project's sources import
law program_holds_own:
  for +ns: List<&2, L.Name>
  for +fs: List<&2, W.Source>
  for +js: List<&2, W.Judged>
  for +all_read: {P.walk.why(V.walked(ns, fs, js)) == "" : String}
  for +hash: String
  for +imports: {L.seen.holds(V.own(fs, ns), hash) == True{} : Bool}
  {L.seen.holds(V.reached(ns, fs, js), hash) == True{} : Bool}

# LAW: and what a package it holds imports
law program_holds_imports:
  for +ns: List<&2, L.Name>
  for +fs: List<&2, W.Source>
  for +js: List<&2, W.Judged>
  for +all_read: {P.walk.why(V.walked(ns, fs, js)) == "" : String}
  for +pack: String
  for +there: {L.seen.holds(V.reached(ns, fs, js), pack) == True{} : Bool}
  for +hash: String
  for +imports: {L.seen.holds(Held.imported(ns, js, pack), hash) == True{} : Bool}
  {L.seen.holds(V.reached(ns, fs, js), hash) == True{} : Bool}

# LAW: and no more: it is inside every list of packages that holds what the
# sources import and what its own packages import, so a package that only a
# tool brings into the lock is not in it
law program_holds_no_more:
  for +ns: List<&2, L.Name>
  for +fs: List<&2, W.Source>
  for +js: List<&2, W.Judged>
  for +all: List<&2, String>
  for +own: {holds.all(all, V.own(fs, ns)) == True{} : Bool}
  for +closed: {holds.imports(all, ns, js, all) == True{} : Bool}
  for +hash: String
  for +there: {L.seen.holds(V.reached(ns, fs, js), hash) == True{} : Bool}
  {L.seen.holds(all, hash) == True{} : Bool}

# ---------------------------------------------------------------------------
# when it is said

# LAW: a command that writes the lock as it was says nothing
law same_lock_quiet:
  for +was: String
  for +path: String
  for +world: W.World
  for +pl: P.Plan
  for same: {P.put.plan(pl, path) == P.Put{was} : P.Wrote}
  {V.noted(was, path, world, pl) == [] : List<&2, String>}

# LAW: nor does one that writes no lock, as when it refuses
law no_lock_quiet:
  for +was: String
  for +path: String
  for +world: W.World
  for +pl: P.Plan
  for kept: {P.put.plan(pl, path) == P.Kept{} : P.Wrote}
  {V.noted(was, path, world, pl) == [] : List<&2, String>}

# LAW: and one that writes another says it of the names in the lock it writes
# and in the ledger that goes with it, for the packages the project can move
law new_lock_said:
  for +was: String
  for +path: String
  for +world: W.World
  for +pl: P.Plan
  for +text: String
  for wrote: {P.put.plan(pl, path) == P.Put{text} : P.Wrote}
  for other: {String.eq(text, was) == False{} : Bool}
  for +ns: List<&2, L.Name>
  for names: {V.known(L.ledger.names(P.ledger.next(world)), L.names.read(text)) == ns : List<&2, L.Name>}
  {V.noted(was, path, world, pl)
    == List.append(&2, String, V.lines(V.movable(V.doubles(V.versions(ns, V.files(world), _u => V.judged(world)),
      P.ledger.next(world), ns, V.upgrade.of(world))), V.naming(P.ledger.next(world), ns)),
      B.lines(B.movable(B.all(V.deps(P.ledger.next(world)))))) : List<&2, String>}

# LAW: `ez doctor` says it for all of them
law doctor_says_all:
  for +locked: List<&2, L.Name>
  for +args: W.Args
  for +ledger: Maybe<&2, Book.Book>
  for +fs: W.Listing
  for read: Maybe<&2, P.Fronts>
  for sure: {H.names.held(fs, read) == read : Maybe<&2, P.Fronts>}
  for +hs: List<&2, H.Heard>
  for +ups: List<&2, LU.Reply>
  for +ns: List<&2, L.Name>
  for names: {V.known(L.ledger.names(DW.read.of(ledger)), locked) == ns : List<&2, L.Name>}
  {Said.relocked(locked, H.World{args, ledger, fs, read, sure, hs, ups})
    == List.append(&2, String, V.lines(V.doubles(V.versions(ns, P.listing.files(fs), _u => H.scan(hs)),
      DW.read.of(ledger), ns, None{}), V.naming(DW.read.of(ledger), ns)), B.lines(B.all(V.deps(DW.read.of(ledger)))))
    : List<&2, String>}

# LAW: all of them is every package with a version among those there at more
# than one, and no other
law doctor_names_all:
  for +vs: List<&2, V.Version>
  for +led: M.Read
  for +ns: List<&2, L.Name>
  for +upgrade: Maybe<&2, String>
  for +name: String
  {has(V.doubles(vs, led, ns, upgrade), name) == has.version(vs, name) : Bool}

# LAW: and the commands that write the lock name exactly the ones of them the
# project can move
law lock_names_movable:
  for ds: List<&2, V.Double>
  for +name: String
  {has(V.movable(ds), name) == has.movable(ds, name) : Bool}

# LAW: which it can when a command it can run may leave one version, and only
# then, and not when ez.toml keeps two
law movable_when_a_command_helps:
  for +name: String
  for +vs: List<&2, V.Version>
  for +led: M.Read
  for +ls: List<&2, L.Name>
  for +upgrade: Maybe<&2, String>
  {V.is_movable(V.double(name, vs, led, ls, upgrade))
    == Bool.and(Bool.not(V.is_kept(L.ledger.names(led), name)),
      can.move(V.own.nvs(vs), V.turn(vs), V.newest(name, vs),
        some.dependency(TP.tidy(ls, V.behind(vs, V.newest(name, vs))), V.deps(led), upgrade), led)) : Bool}

# LAW: it keeps two when it records two that differ
law recorded_twice_left_alone:
  for +name: String
  for +vs: List<&2, V.Version>
  for +led: M.Read
  for +ls: List<&2, L.Name>
  for +upgrade: Maybe<&2, String>
  for +one: String
  for +two: String
  for first: {recorded(L.ledger.names(led), one) == True{} : Bool}
  for second: {recorded(L.ledger.names(led), two) == True{} : Bool}
  for +part1: {String.eq(Named.hub.part(one), name) == True{} : Bool}
  for +part2: {String.eq(Named.hub.part(two), name) == True{} : Bool}
  for +other: {String.eq(one, two) == False{} : Bool}
  {V.is_movable(V.double(name, vs, led, ls, upgrade)) == False{} : Bool}

# ---------------------------------------------------------------------------
# it is a note

# LAW: lines said after a plan change nothing it writes
law note_writes_nothing:
  for es: List<&2, P.Effect>
  for +ls: List<&2, String>
  for +path: String
  {P.put.in(List.append(&2, P.Effect, es, P.says.of(ls, [])), path) == P.put.in(es, path) : P.Wrote}

# LAW: `ez lock` runs its own plan, with the note said last, and ends as that
# plan ends
law lock_runs_its_plan:
  for +held: Maybe<&2, H.Held>
  for +back: U.Back
  for +world: W.World
  for +pl: P.Plan
  {Said.locked(held, back, world, pl)
    == P.Plan{List.append(&2, P.Effect, P.effects(U.ran(back, pl, world)),
      P.says.of(Said.lock(held, back, world, U.ran(back, pl, world)), [])), R.outcome(U.ran(back, pl, world))}
    : P.Plan}

# LAW: and so does `ez add`
law add_runs_its_plan:
  for +ws: Rel.Ws
  for +at: Rd.At
  for +was: String
  for +pl: P.Plan
  {Said.added(ws, at, was, pl)
    == P.Plan{List.append(&2, P.Effect, P.effects(pl), P.says.of(Said.add(at, ws, was, pl), [])), R.outcome(pl)}
    : P.Plan}

# LAW: and `ez remove`
law remove_runs_its_plan:
  for +ws: Rel.Ws
  for +at: Rd.Left
  for +was: String
  for +pl: P.Plan
  {Said.removed(ws, at, was, pl)
    == P.Plan{List.append(&2, P.Effect, P.effects(pl), P.says.of(Said.remove(at, ws, was, pl), [])), R.outcome(pl)}
    : P.Plan}

# LAW: and `ez doctor`
law doctor_runs_its_plan:
  for +kw: Kept.World
  for +pl: P.Plan
  {Said.doctored(kw, pl)
    == P.Plan{List.append(&2, P.Effect, P.effects(pl), P.says.of(Said.doctor(kw), [])), R.outcome(pl)} : P.Plan}

# ---------------------------------------------------------------------------
# what it advises

# LAW: when the project is told to import the version its packages do, the
# project is all that imports any other, so the move leaves one
law advised_move_leaves_one:
  for +vs: List<&2, V.Version>
  for +nv: String
  for +told: {V.turn(vs) == nv : String}
  for +some: {String.is_empty(nv) == False{} : Bool}
  {rest.own(vs, nv) == True{} : Bool}
