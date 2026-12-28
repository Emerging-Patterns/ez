# When `ez add` moves a dependency the ledger already records to another
# package, every line of a `.bend` file `git ls-files` lists that imports the
# old one imports the new one afterwards, in the one plan that writes ez.toml
# and the lock. A line that names the old `<name>@<version>` names the new
# one, or the new hash when the new source has no name. One that names the old
# `0x` hash names the new hash, or the new `<name>@<version>` when the old
# source had no name to import it by, so a hub version replaced by a commit
# and then by the next version is imported by that version. Every other line is left byte for
# byte, a file with no such line is not written, and neither is a file under
# `.ez/`, which is a package's and not the project's. An add that moves
# nothing rewrites nothing, and neither does one that records a package under
# a name the ledger does not have, so a version added beside another
# (laws/DependencyNameChosen.bend) leaves the lines that import the other. The
# lock is made from the files as the add leaves them.
#
# The laws are over the moves an add makes (`Mvs.of`), what a listed file
# holds afterwards (`Mvs.next`), and the files the plan writes
# (`Mvs.writes.of`); laws/AddRemoveRelock.bend says the plan runs those
# writes, and that the lock reads the listing they leave. A line imports a
# package when it starts `import <hash or name>/` at column 0, and how one is
# rewritten is laws/UpgradeRewritesImports.bend's and
# laws/RewriteKeepsOtherLines.bend's, for moves as `moves.ok` has them. A file
# git does not list is not read, so it is left as it is. In a workspace the
# files are the ones git lists under the root, and the other members' ledgers
# move too (laws/WorkspaceAddMovesMembers.bend).
#
# also rests on: laws/UpgradeRewritesImports.bend,
# laws/RewriteKeepsOtherLines.bend, laws/AddRemoveRelock.bend
import Base
import ../src/ledger/manifest.bend as M
import ../src/ledger/upgrade.bend as U
import ../src/lock/plan.bend as P
import ../src/lock/world.bend as W
import ../src/add/moves.bend as Mvs
import ../src/add/world.bend as A
import ../src/add/relock.bend as AR
import ./UpgradeRewritesImports.bend as L1
import ./RewriteKeepsOtherLines.bend as L2
import ./defs/WorldAfterLock.bend as D2

# ---------------------------------------------------------------------------
# what moves

# LAW: a hub package moved to another version moves its hash and its name
law moves_hub:
  for name: String
  for entry: String
  for next: String
  for +oh: String
  for +nh: String
  for +on: String
  for +nn: String
  for hash: {Mvs.moved(oh, nh) == True{} : Bool}
  for +named: {Mvs.moved(on, nn) == True{} : Bool}
  for full: {String.is_empty(nn) == False{} : Bool}
  {Mvs.of(M.Dep{name, oh, entry, M.Hub{on}}, M.Dep{name, nh, next, M.Hub{nn}})
    == [U.Swap{oh, nh}, U.Swap{on, nn}] : List<&2, U.Swap>}

# LAW: a git package moves its hash, which is all an import names it by, to
# what an import names the new one by: another commit's hash, or a hub
# package's name
law moves_git:
  for +old: M.Dep
  for +new: M.Dep
  for git: {M.source.is_git(M.source.dep(old)) == True{} : Bool}
  for hash: {Mvs.moved(M.dep.hash(old), Mvs.spelled(new)) == True{} : Bool}
  {Mvs.of(old, new) == [U.Swap{M.dep.hash(old), Mvs.spelled(new)}] : List<&2, U.Swap>}

# LAW: a hub package replaced by a git one moves its hash and its name to the
# new hash
law moves_hub_to_git:
  for +old: M.Dep
  for +new: M.Dep
  for +git: {M.source.is_git(M.source.dep(new)) == True{} : Bool}
  for +hash: {Mvs.moved(M.dep.hash(old), M.dep.hash(new)) == True{} : Bool}
  for +named: {Mvs.moved(Mvs.named(M.source.dep(old)), M.dep.hash(new)) == True{} : Bool}
  {Mvs.of(old, new) == [U.Swap{M.dep.hash(old), M.dep.hash(new)},
    U.Swap{Mvs.named(M.source.dep(old)), M.dep.hash(new)}] : List<&2, U.Swap>}

# LAW: a dependency added again as it is moves nothing
law moves_same:
  for +dep: M.Dep
  {Mvs.of(dep, dep) == [] : List<&2, U.Swap>}

# LAW: and so does one under a name the ledger does not have, whatever other
# versions of the package it records
law new_name_moves_nothing:
  for +aw: A.World
  for new: {M.find(A.deps(aw), M.dep.name(AR.dep(aw))) == M.Dep{"", "", "", M.Hub{""}} : M.Dep}
  {AR.swaps(aw) == [] : List<&2, U.Swap>}

# LAW: and an add with no move writes no file and leaves the lock the files
# git lists as they are
law no_move_writes_nothing:
  for +w: AR.World
  for none: {AR.swaps(AR.add(w)) == [] : List<&2, U.Swap>}
  {AR.moves(w) == [] : List<&2, P.Effect>}

# LAW: the listing with no move
law no_move_keeps_listing:
  for listing: W.Listing
  {Mvs.listing([], listing) == listing : W.Listing}

# ---------------------------------------------------------------------------
# what a listed file holds afterwards

# LAW: a line that names what moved names what it moved to
law add_rewrites_imports:
  for +ss: List<&2, U.Swap>
  for +at: String
  for +text: String
  for +i: Nat
  for +old: String
  for +new: String
  for own: {String.starts_with(at, ".ez/") == False{} : Bool}
  for +ok: {D2.moves.ok(ss) == True{} : Bool}
  for +to: {L1.moved.to(ss, old) == Some{new} : Maybe<&2, String>}
  for hit: {String.starts_with(D2.line.at(String.lines(text), i), U.reimport.head(old)) == True{} : Bool}
  {String.starts_with(D2.line.at(String.lines(Mvs.next(at, ss, text)), i), U.reimport.head(new)) == True{}
    : Bool}

# LAW: every other line is left byte for byte
law add_leaves_other_lines:
  for +ss: List<&2, U.Swap>
  for +at: String
  for +text: String
  for +i: Nat
  for own: {String.starts_with(at, ".ez/") == False{} : Bool}
  for +ok: {D2.moves.ok(ss) == True{} : Bool}
  for miss: {L2.names.none(ss, D2.line.at(String.lines(text), i)) == True{} : Bool}
  {D2.line.at(String.lines(Mvs.next(at, ss, text)), i) == D2.line.at(String.lines(text), i) : String}

# LAW: and a file under `.ez/` is left whole
law add_leaves_packages:
  for +ss: List<&2, U.Swap>
  for +at: String
  for +text: String
  for ez: {String.starts_with(at, ".ez/") == True{} : Bool}
  {Mvs.next(at, ss, text) == text : String}

# LAW: the lock reads each listed file as the add leaves it
law add_listing_next:
  for +ss: List<&2, U.Swap>
  for +at: String
  for +text: String
  for tl: List<&2, W.Source>
  {Mvs.sources(ss, W.Source{at, text} <> tl) == W.Source{at, Mvs.next(at, ss, text)} <> Mvs.sources(ss, tl)
    : List<&2, W.Source>}

# ---------------------------------------------------------------------------
# what is written

# LAW: a listed file the moves change is written as they leave it
law add_writes_changed:
  for +ss: List<&2, U.Swap>
  for +at: String
  for +text: String
  for tl: List<&2, W.Source>
  for ne: {String.eq(Mvs.next(at, ss, text), text) == False{} : Bool}
  {Mvs.writes.of(ss, W.Source{at, text} <> tl) == P.Write{at, Mvs.next(at, ss, text)} <> Mvs.writes.of(ss, tl)
    : List<&2, P.Effect>}

# LAW: and one none of whose lines names what moved is not
law add_skips_unnamed:
  for +ss: List<&2, U.Swap>
  for +at: String
  for +text: String
  for tl: List<&2, W.Source>
  for none: {L2.names.none.all(ss, String.lines(text)) == True{} : Bool}
  {Mvs.writes.of(ss, W.Source{at, text} <> tl) == Mvs.writes.of(ss, tl) : List<&2, P.Effect>}

# whether a listing holds a file at a path. Law vocabulary.
def listed(fs: List<&2, W.Source>, +at: String) -> Bool:
  match fs:
    case []:
      False{}
    case W.Source{+p, _text} <> tl:
      rest = listed(tl, at)
      Bool.or(String.eq(p, at), rest)

# LAW: no file git does not list is written
law add_writes_only_listed:
  for +ss: List<&2, U.Swap>
  for +fs: List<&2, W.Source>
  for +at: String
  for +miss: {listed(fs, at) == False{} : Bool}
  {P.put.in(Mvs.writes.of(ss, fs), at) == P.Kept{} : P.Wrote}
