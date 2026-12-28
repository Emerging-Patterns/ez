# In a workspace, `ez add` of a package other members record too moves it in
# every one of them, in the one plan that writes the ledger it runs in and
# the root's lock, so the workspace keeps one version of it. An entry of the
# root's ledger or a member's records the package added, whatever key it has,
# when both are hub packages of one name part, or both are git sources of one
# url, as the root reads it, and one entry file, which a git package's hash is
# taken from. Such an entry takes the hash, the entry and the version or
# commit the add records, and keeps its own key, url and vendor bit. Every
# other dependency, every tool and the package table of that ledger are as
# they were, a ledger that records no such entry is not written, and an
# ez.toml under the root that is no member's is left alone.
#
# A workspace may record a hub package at more than one version, each under a
# key of its own (laws/DependencyNameChosen.bend). An add that finds it so,
# or that is given `--rename`, replaces only what the key it records was
# pinned at, in any ledger. It moves every entry pinned so, whatever its key,
# and leaves every other version as it was, so entries at one version are at
# one version afterwards, and no import line is moved off a version a ledger
# still records. Under a key no ledger has it moves nothing. Only ledgers and
# import lines move: a tree another member commits for a vendored package,
# and the `.gitignore` line that keeps it, are left as they were. When the
# ledgers this leaves cannot be joined, as when two members give one key to
# two packages, the add refuses and writes nothing.
#
# An add given `--rename` with the key of another package puts the one it
# adds in that package's place (laws/DependencyNameChosen.bend), and does so
# in every ledger: an entry of the hash replaced takes what the add records,
# whatever its key, and keeps its key and its vendor bit. A path is written
# from the directory of the ledger the entry is in, so that the root reads it
# as it reads the add's. That it does is checked when the add runs, and is
# proved here for a hub package, a URL and an absolute path; an entry it did
# not hold for would be left as it was.
#
# Import lines move with it in every file git lists under the root
# (laws/AddMovesImports.bend), for what each ledger's entry moved from, and
# so does each import of a member by its hash, when moving that member's own
# imports moved its hash, as laws/HashedMemberMovesCascade.bend moves it.
#
# also rests on: laws/WorkspaceAddRemoveRelock.bend,
# laws/WorkspaceOnePinPerSource.bend, laws/AddMovesImports.bend,
# laws/HashedMemberMovesCascade.bend,
# laws/WorkspaceAddRefusalWritesNothing.bend
import Base
import ../src/ez/named.bend as Named
import ../src/pkg/path.bend as Path
import ../src/ledger/manifest.bend as M
import ../src/ledger/render.bend as Rend
import ../src/ledger/upgrade.bend as U
import ../src/lock/plan.bend as P
import ../src/lock/book.bend as Book
import ../src/lock/asks.bend as Asks
import ../src/add/moves.bend as Mvs
import ../src/ws/workspace.bend as WWorkspace
import ../src/ws/joint.bend as J
import ../src/ws/spread.bend as Sp

# ---------------------------------------------------------------------------
# one entry. An add moves (`Sp.Moving`) the entries pinned at `olds`, a hub
# package's version or a git source's commit, to the dependency it records, as
# the root reads it. `dir` is the directory of the ledger the entry is in.
# These say how one is moved when the add does not replace its package with
# another (`Sp.repin`), which is what is left of it then (`others_are_moved`).

# LAW: an add with no `--rename`, of a package the workspace records at one
# version, replaces what every entry is pinned at
law plain_replaces_every_version:
  for +key: String
  for pre: List<&2, M.Dep>
  for +own: M.Dep
  for +tl: List<&2, M.Dep>
  {Sp.held(Sp.olds("", key, False{}, List.append(&2, M.Dep, pre, own <> tl)), Sp.pin(M.source.dep(own)))
    == True{} : Bool}

# LAW: any add replaces what the key it records is pinned at, in any ledger
law every_add_replaces_its_key:
  for +rename: String
  for +several: Bool
  for pre: List<&2, M.Dep>
  for +own: M.Dep
  for +tl: List<&2, M.Dep>
  {Sp.held(Sp.olds(rename, M.dep.name(own), several, List.append(&2, M.Dep, pre, own <> tl)),
    Sp.pin(M.source.dep(own))) == True{} : Bool}

# LAW: one given `--rename` replaces nothing for an entry of another key
law rename_replaces_no_other:
  for +rename: String
  for +key: String
  for +several: Bool
  for +own: M.Dep
  for +tl: List<&2, M.Dep>
  for given: {String.is_empty(rename) == False{} : Bool}
  for ne: {String.eq(M.dep.name(own), key) == False{} : Bool}
  {Sp.olds(rename, key, several, own <> tl) == Sp.olds(rename, key, several, tl) : List<&2, String>}

# LAW: nor does one of a package the workspace records at several versions
law several_replace_no_other:
  for +rename: String
  for +key: String
  for +own: M.Dep
  for +tl: List<&2, M.Dep>
  for ne: {String.eq(M.dep.name(own), key) == False{} : Bool}
  {Sp.olds(rename, key, True{}, own <> tl) == Sp.olds(rename, key, True{}, tl) : List<&2, String>}

# LAW: a hub package is recorded at several versions when two entries of its
# name part are at two, whatever lies between them
law two_versions_are_several:
  for +nv: String
  for ka: String
  for ha: String
  for ea: String
  for +va: String
  for +mid: List<&2, M.Dep>
  for +kb: String
  for +hb: String
  for +eb: String
  for +vb: String
  for +tl: List<&2, M.Dep>
  for +pa: {Sp.part.eq(Named.hub.part(va), Named.hub.part(nv)) == True{} : Bool}
  for +pb: {Sp.part.eq(Named.hub.part(vb), Named.hub.part(nv)) == True{} : Bool}
  for +ne: {String.eq(vb, va) == False{} : Bool}
  {Sp.several(M.Hub{nv}, M.Dep{ka, ha, ea, M.Hub{va}} <>
    List.append(&2, M.Dep, mid, M.Dep{kb, hb, eb, M.Hub{vb}} <> tl)) == True{} : Bool}

# LAW: an entry pinned at nothing the add replaces is as it was
law repin_other_pin:
  for +dir: String
  for +olds: List<&2, String>
  for +own: M.Dep
  for +dep: M.Dep
  for other: {Sp.held(olds, Sp.pin(M.source.dep(own))) == False{} : Bool}
  {Sp.repin(dir, own, Sp.Moving{olds, dep}) == own : M.Dep}

# LAW: two entries for one version of a hub package are for one version
# afterwards, whatever their keys and wherever they are
law one_version_stays_one:
  for mv: Sp.Moving
  for +nv: String
  for +da: String
  for +ka: String
  for +ha: String
  for +ea: String
  for +db: String
  for +kb: String
  for +hb: String
  for +eb: String
  {M.source.dep(Sp.repin(da, M.Dep{ka, ha, ea, M.Hub{nv}}, mv))
    == M.source.dep(Sp.repin(db, M.Dep{kb, hb, eb, M.Hub{nv}}, mv)) : M.Source}

# LAW: an entry the add moves, for a hub package of the added name part, takes
# what the add records, under its own key
law repin_hub:
  for +dir: String
  for +olds: List<&2, String>
  for +key: String
  for +oh: String
  for +oe: String
  for +on: String
  for name: String
  for +nh: String
  for +ne: String
  for +nn: String
  for pick: {Sp.held(olds, on) == True{} : Bool}
  for full: {String.is_empty(Named.hub.part(nn)) == False{} : Bool}
  for part: {String.eq(Named.hub.part(on), Named.hub.part(nn)) == True{} : Bool}
  {Sp.repin(dir, M.Dep{key, oh, oe, M.Hub{on}}, Sp.Moving{olds, M.Dep{name, nh, ne, M.Hub{nn}}})
    == M.Dep{key, nh, ne, M.Hub{nn}} : M.Dep}

# LAW: and one of another name part is as it was
law repin_other_hub:
  for +dir: String
  for +olds: List<&2, String>
  for +key: String
  for +oh: String
  for +oe: String
  for +on: String
  for +name: String
  for +nh: String
  for +ne: String
  for +nn: String
  for part: {String.eq(Named.hub.part(on), Named.hub.part(nn)) == False{} : Bool}
  {Sp.repin(dir, M.Dep{key, oh, oe, M.Hub{on}}, Sp.Moving{olds, M.Dep{name, nh, ne, M.Hub{nn}}})
    == M.Dep{key, oh, oe, M.Hub{on}} : M.Dep}

# LAW: one for a git source of the added url and entry takes the hash,
# commit, tag, root and narHash the add records, and keeps its own key, url
# and vendor bit
law repin_git:
  for +dir: String
  for +olds: List<&2, String>
  for +key: String
  for +oh: String
  for +entry: String
  for +url: String
  for +rev: String
  for +tag: String
  for +root: String
  for +nar: String
  for +vend: Bool
  for name: String
  for +nh: String
  for +nu: String
  for +nrev: String
  for +ntag: String
  for +nroot: String
  for +nnar: String
  for +nvend: Bool
  for pick: {Sp.held(olds, rev) == True{} : Bool}
  for same: {String.eq(Path.anchor(dir, url), nu) == True{} : Bool}
  {Sp.repin(dir, M.Dep{key, oh, entry, M.Git{url, rev, tag, root, nar, vend}},
    Sp.Moving{olds, M.Dep{name, nh, entry, M.Git{nu, nrev, ntag, nroot, nnar, nvend}}})
    == M.Dep{key, nh, entry, M.Git{url, nrev, ntag, nroot, nnar, vend}} : M.Dep}

# LAW: and one of another url is as it was
law repin_other_git:
  for +dir: String
  for +olds: List<&2, String>
  for +key: String
  for +oh: String
  for +oe: String
  for +url: String
  for +rev: String
  for +tag: String
  for +root: String
  for +nar: String
  for +vend: Bool
  for +name: String
  for +nh: String
  for +ne: String
  for +nu: String
  for +nrev: String
  for +ntag: String
  for +nroot: String
  for +nnar: String
  for +nvend: Bool
  for other: {String.eq(Path.anchor(dir, url), nu) == False{} : Bool}
  {Sp.repin(dir, M.Dep{key, oh, oe, M.Git{url, rev, tag, root, nar, vend}},
    Sp.Moving{olds, M.Dep{name, nh, ne, M.Git{nu, nrev, ntag, nroot, nnar, nvend}}})
    == M.Dep{key, oh, oe, M.Git{url, rev, tag, root, nar, vend}} : M.Dep}

# ---------------------------------------------------------------------------
# one entry of a package the add replaces with another. `gone` is the entry
# replaced, as the root reads it, and blank when there is none.

# LAW: with no `--rename` no package is replaced with another
law gone_needs_rename:
  for +was: M.Dep
  for +dep: M.Dep
  {Sp.gone("", was, dep) == M.Dep{"", "", "", M.Hub{""}} : M.Dep}

# LAW: with one, what the workspace has under the key is, when it is of
# another package
law gone_is_what_the_key_had:
  for +rename: String
  for +was: M.Dep
  for +dep: M.Dep
  for given: {String.is_empty(rename) == False{} : Bool}
  for another: {Sp.other(was, dep) == True{} : Bool}
  {Sp.gone(rename, was, dep) == was : M.Dep}

# LAW: and another version of the package is not, nor a workspace member
law gone_same_package:
  for +rename: String
  for +was: M.Dep
  for +dep: M.Dep
  for same: {Sp.other(was, dep) == False{} : Bool}
  {Sp.gone(rename, was, dep) == M.Dep{"", "", "", M.Hub{""}} : M.Dep}

# LAW: a hub package and a git one are two packages, whatever their names
law hub_and_git_are_two:
  for +key: String
  for +hash: String
  for +entry: String
  for +nv: String
  for +dep: M.Dep
  for git: {M.source.is_git(M.source.dep(dep)) == True{} : Bool}
  {Sp.other(M.Dep{key, hash, entry, M.Hub{nv}}, dep) == True{} : Bool}

# LAW: an entry of the hash replaced, but a workspace member's, takes the
# hash, the entry and the source the add records, under its own key, once the
# ledger can name that source and has not got it yet
law replaced_in_every_ledger:
  for +dir: String
  for +own: M.Dep
  for +gone: M.Dep
  for +olds: List<&2, String>
  for +dep: M.Dep
  for +member: {Named.member.src(M.source.dep(own)) == False{} : Bool}
  for +full: {String.is_empty(M.dep.hash(gone)) == False{} : Bool}
  for +hash: {String.eq(M.dep.hash(own), M.dep.hash(gone)) == True{} : Bool}
  for +open: {Sp.settled(dir, own, dep) == False{} : Bool}
  for +reads: {Sp.reads(dir, M.source.dep(dep)) == True{} : Bool}
  {Sp.change(dir, own, Sp.Change{gone, Sp.Moving{olds, dep}}) == M.Dep{M.dep.name(own), M.dep.hash(dep),
    M.dep.entry(dep), Rend.revend(M.source.vendor(M.source.dep(own)), Sp.source.from(dir, M.source.dep(dep)))} : M.Dep}

# LAW: and the root then reads that source as the add's
law replaced_reads_back:
  for +dir: String
  for +src: M.Source
  for reads: {Sp.reads(dir, src) == True{} : Bool}
  {J.source.at(dir, Sp.source.from(dir, src)) == src : M.Source}

# LAW: a ledger can name every hub package
law reads_hub:
  for +dir: String
  for +nv: String
  {Sp.reads(dir, M.Hub{nv}) == True{} : Bool}

# LAW: and every git source with a URL or an absolute path
law reads_fixed:
  for +dir: String
  for +url: String
  for +rev: String
  for +tag: String
  for +root: String
  for +nar: String
  for +vend: Bool
  for +fixed: {Path.fixed(url) == True{} : Bool}
  {Sp.reads(dir, M.Git{url, rev, tag, root, nar, vend}) == True{} : Bool}

# LAW: an entry of any other hash is moved as one no package is replaced for
law others_are_moved:
  for +dir: String
  for +own: M.Dep
  for +gone: M.Dep
  for +olds: List<&2, String>
  for +dep: M.Dep
  for other: {String.eq(M.dep.hash(own), M.dep.hash(gone)) == False{} : Bool}
  {Sp.change(dir, own, Sp.Change{gone, Sp.Moving{olds, dep}}) == Sp.repin(dir, own, Sp.Moving{olds, dep}) : M.Dep}

# LAW: and so is every one when no package is replaced
law none_replaced_all_moved:
  for +dir: String
  for +own: M.Dep
  for +olds: List<&2, String>
  for +dep: M.Dep
  {Sp.change(dir, own, Sp.Change{M.Dep{"", "", "", M.Hub{""}}, Sp.Moving{olds, dep}})
    == Sp.repin(dir, own, Sp.Moving{olds, dep}) : M.Dep}

# LAW: an entry for a workspace member is as it was, whatever is added
law change_member:
  for +dir: String
  for +key: String
  for +oh: String
  for +oe: String
  for +path: String
  for +named: String
  for +ch: Sp.Change
  {Sp.change(dir, M.Dep{key, oh, oe, M.Member{path, named}}, ch) == M.Dep{key, oh, oe, M.Member{path, named}} : M.Dep}

# LAW: and every entry keeps its key
law change_keeps_key:
  for +dir: String
  for +own: M.Dep
  for +ch: Sp.Change
  {M.dep.name(Sp.change(dir, own, ch)) == M.dep.name(own) : String}

# ---------------------------------------------------------------------------
# one ledger

# LAW: in a ledger, the dependency of a key afterwards is the one it was, so
# moved
law ledger_changes_each:
  for +dir: String
  for ds: List<&2, M.Dep>
  for +ch: Sp.Change
  for +key: String
  {M.find(Sp.changes(dir, ds, ch), key) == Sp.change(dir, M.find(ds, key), ch) : M.Dep}

# LAW: and its package table and its tools are as they were
law ledger_keeps_rest:
  for +dir: String
  for name: String
  for entry: String
  for bin: String
  for hub: String
  for pubas: String
  for pubver: String
  for ds: List<&2, M.Dep>
  for ts: List<&2, M.Cli>
  for +ch: Sp.Change
  {Sp.change.ledger(dir, M.Manifest{name, entry, bin, hub, pubas, pubver, ds, ts}, ch)
    == M.Manifest{name, entry, bin, hub, pubas, pubver, Sp.changes(dir, ds, ch), ts} : M.Manifest}

# LAW: a member's ledger the add moves nothing in keeps its bytes
law member_same_keeps_bytes:
  for +dir: String
  for +book: Book.Book
  for +ch: Sp.Change
  for +mm: M.Manifest
  for rd: {Book.read(book) == M.Good{mm} : M.Read}
  for same: {String.eq(Rend.show(Sp.change.ledger(dir, mm, ch)), Rend.show(mm)) == True{} : Bool}
  {Sp.member.book(dir, book, ch) == book : Book.Book}

# LAW: and one it moves is the ledger with its entries moved, its ez.toml as
# what was asked for (laws/WrittenLedgerIsAsks.bend) beside the pins
law member_moved_rendered:
  for +dir: String
  for +book: Book.Book
  for +ch: Sp.Change
  for +mm: M.Manifest
  for rd: {Book.read(book) == M.Good{mm} : M.Read}
  for moved: {String.eq(Rend.show(Sp.change.ledger(dir, mm, ch)), Rend.show(mm)) == False{} : Bool}
  {Sp.member.book(dir, book, ch)
    == Asks.book(Asks.show(Asks.written(Some{book}), Sp.change.ledger(dir, mm, ch)), Sp.change.ledger(dir, mm, ch))
    : Book.Book}

# ---------------------------------------------------------------------------
# every ledger under the root

# LAW: a listed ez.toml that is a member's holds afterwards what its ledger
# moves to, read from its directory
law found_member:
  for +dirs: List<&2, List<&2, String>>
  for +at: String
  for +book: Book.Book
  for tl: List<&2, J.Found>
  for +ch: Sp.Change
  for +ledger: WWorkspace.Ledger
  for own: {WWorkspace.ledger.of(at, Book.text(book)) == Some{ledger} : Maybe<&2, WWorkspace.Ledger>}
  for yes: {WWorkspace.has(dirs, WWorkspace.ledger.dir(ledger)) == True{} : Bool}
  {Sp.founds(J.Found{at, book} <> tl, dirs, ch)
    == J.Found{at, Sp.member.book(WWorkspace.segs.text(WWorkspace.ledger.dir(ledger)), book, ch)}
      <> Sp.founds(tl, dirs, ch) : List<&2, J.Found>}

# LAW: and one that is not holds what it held
law found_other:
  for +dirs: List<&2, List<&2, String>>
  for +at: String
  for +book: Book.Book
  for tl: List<&2, J.Found>
  for +ch: Sp.Change
  for +ledger: WWorkspace.Ledger
  for own: {WWorkspace.ledger.of(at, Book.text(book)) == Some{ledger} : Maybe<&2, WWorkspace.Ledger>}
  for no: {WWorkspace.has(dirs, WWorkspace.ledger.dir(ledger)) == False{} : Bool}
  {Sp.founds(J.Found{at, book} <> tl, dirs, ch) == J.Found{at, book} <> Sp.founds(tl, dirs, ch)
    : List<&2, J.Found>}

# LAW: a ledger whose text moves is written as the lock reads it, with a line
# that says so
law ledger_written:
  for +name: String
  for +at: String
  for +old: String
  for +new: String
  for rest: List<&2, P.Effect>
  for ne: {String.eq(new, old) == False{} : Bool}
  {Sp.write(name, at, old, new, rest) == P.Write{at, new} <> (P.Say{Sp.says(name, at)} <> rest)
    : List<&2, P.Effect>}

# LAW: and one whose text does not is not written
law ledger_not_written:
  for +name: String
  for +at: String
  for +text: String
  for rest: List<&2, P.Effect>
  {Sp.write(name, at, text, text, rest) == rest : List<&2, P.Effect>}

# LAW: every listed ledger is written so, from what it held to what it holds
law founds_written:
  for +name: String
  for +at: String
  for +old: Book.Book
  for +new: Book.Book
  for os: List<&2, J.Found>
  for ns: List<&2, J.Found>
  {Sp.writes(name, J.Found{at, old} <> os, J.Found{at, new} <> ns)
    == Sp.write(name, at, Book.text(old), Book.text(new), Sp.writes(name, os, ns)) : List<&2, P.Effect>}

# ---------------------------------------------------------------------------
# the imports

# LAW: what each entry of a ledger is imported by moves to what the entry
# moves to
law ledger_moves_imports:
  for +dir: String
  for +own: M.Dep
  for tl: List<&2, M.Dep>
  for +ch: Sp.Change
  {Sp.swaps.deps(dir, own <> tl, ch) == Mvs.join(Mvs.of(own, Sp.change(dir, own, ch)), Sp.swaps.deps(dir, tl, ch))
    : List<&2, U.Swap>}

# LAW: moves joined to others keep every one of the others
law join_keeps_rest:
  for ss: List<&2, U.Swap>
  for +rest: List<&2, U.Swap>
  for +sw: U.Swap
  for held: {Mvs.has(rest, sw) == True{} : Bool}
  {Mvs.has(Mvs.join(ss, rest), sw) == True{} : Bool}

# LAW: and hold every one joined
law join_holds_each:
  for ss: List<&2, U.Swap>
  for +rest: List<&2, U.Swap>
  for +sw: U.Swap
  for held: {Mvs.has(ss, sw) == True{} : Bool}
  {Mvs.has(Mvs.join(ss, rest), sw) == True{} : Bool}
