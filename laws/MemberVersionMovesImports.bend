# A member that publishes under a name is imported by it
# (laws/PublishedMemberImportedByName.bend), and the name holds its version. So
# raising the version, or changing `publish-as`, leaves every import line
# naming what the member no longer goes by. What a line may name for a member
# is a hash the lock being rewritten records for it, a hash it has now, the
# name it is published under now at any version no ledger records, or a name
# that lock records for it under a `publish-as` it has no longer. The lock
# file cannot tell a version of long ago, but the name can: it is the member's,
# and no ledger records it, so the lock would refuse the line as it stands. So
# a branch from before a release moves after it, with or without a lock file,
# and so does a line with a version nobody published. A hash the lock no longer
# records cannot be told from any other, and is left.
#
# The hub may hold somebody else's package under the name a member publishes
# under. A version of it that a ledger records, under a name of its own, stays.
# One that no ledger records moves to the member, as any version of that name
# does: the lock takes the name for the member's and would refuse the line.
#
# `ez lock --upgrade` moves each such line, in
# every member and at the root, to the name the member goes by now, or, for a
# member with no name, to its hash as before
# (laws/HashedMemberMovesCascade.bend). Which members it moves is as for
# hashes: every one with no `--package`, the one named otherwise, and any whose
# files the upgrade itself rewrote. So a line that imports a named member by
# its hash is moved to the name too, which is what a member's first
# `publish-as` and `version` calls for. A member whose files are rewritten has
# a new hash, and the rounds of the cascade go on from it.
#
# A name some ledger records is not moved: it is what the member goes by now,
# or a version of a hub package kept beside it under a name of its own, which
# is a package from outside and stays.
#
# A plain `ez lock` refuses a line naming a name the member no longer goes by,
# as it does one naming a hash it no longer has, writes nothing, and names the
# upgrade that moves the line. So does `ez add`, `ez remove`, and an upgrade
# whose `--package` chose another member, in place of the reason the lock
# planner would give, which is one for a package from outside. A line naming the hash a named member still has
# is not stale. Neither asks the hub about a member's name: the lock resolves
# the name a member goes by from the joint ledger
# (laws/PublishedMemberImportedByName.bend, laws/ResolvedNotAsked.bend).
#
# A tree committed under `.ez/` is a package's and not the project's
# (laws/EzTreesAreNoLockRoots.bend): none of its lines is judged, counted or
# rewritten, so an old one stops no lock.
#
# A member that drops its `publish-as` and `version` is moved back to its hash
# only when some ledger still depends on it by a section, since otherwise the
# joint ledger does not hold it.
#
# this is also internal behavior: the laws are over src/ws/moved.bend, and the
# refusal of src/ws/up.bend, which plans with it.
import Base
import ../src/ledger/manifest.bend as M
import ../src/ledger/upgrade.bend as U
import ../src/lock/lock.bend as L
import ../src/lock/book.bend as Book
import ../src/lock/plan.bend as LP
import ../src/lock/world.bend as LW
import ../src/ez/named.bend as Named
import ../src/add/moves.bend as Mvs
import ../src/ws/up.bend as UUp
import ../src/ws/workspace.bend as W
import ../src/ws/joint.bend as J
import ../src/pkg/pkg.bend as K
import ../src/ws/moved.bend as Mv

# LAW: a chosen member that goes by a name moves from anything else a line may
# name for it to that name
law name_chosen:
  for +path: String
  for +to: String
  for +old: String
  for +tl: List<&2, Mv.Held>
  for +now: List<&2, Mv.Held>
  for +base: List<&2, Mv.Held>
  for +only: String
  for +dir: String
  for +name: String
  for +hash: String
  for found: {Mv.at(now, path) == Some{Mv.Held{dir, name, hash}} : Maybe<&2, Mv.Held>}
  for +named: {String.is_empty(to) == False{} : Bool}
  for +other: {String.eq(to, old) == False{} : Bool}
  for +chosen: {U.chosen(only, name) == True{} : Bool}
  {Mv.moves(Mv.Held{path, to, old} <> tl, now, base, only)
    == Mv.Shift{name, old, to} <> Mv.moves(tl, now, base, only) : List<&2, Mv.Shift>}

# LAW: and so does one the upgrade rewrote, chosen or not, which its hash
# tells though its name is the same
law name_rewritten:
  for +path: String
  for +to: String
  for +old: String
  for +tl: List<&2, Mv.Held>
  for +now: List<&2, Mv.Held>
  for +base: List<&2, Mv.Held>
  for +only: String
  for +dir: String
  for +name: String
  for +hash: String
  for found: {Mv.at(now, path) == Some{Mv.Held{dir, name, hash}} : Maybe<&2, Mv.Held>}
  for +named: {String.is_empty(to) == False{} : Bool}
  for +other: {String.eq(to, old) == False{} : Bool}
  for +unchosen: {U.chosen(only, name) == False{} : Bool}
  for +rewritten: {String.eq(hash, Mv.hash.of(Mv.at(base, path))) == False{} : Bool}
  {Mv.moves(Mv.Held{path, to, old} <> tl, now, base, only)
    == Mv.Shift{name, old, to} <> Mv.moves(tl, now, base, only) : List<&2, Mv.Shift>}

# LAW: a member neither chosen nor rewritten is left alone
law name_left:
  for +path: String
  for +to: String
  for +old: String
  for +tl: List<&2, Mv.Held>
  for +now: List<&2, Mv.Held>
  for +base: List<&2, Mv.Held>
  for +only: String
  for +dir: String
  for +name: String
  for +hash: String
  for found: {Mv.at(now, path) == Some{Mv.Held{dir, name, hash}} : Maybe<&2, Mv.Held>}
  for +named: {String.is_empty(to) == False{} : Bool}
  for +unchosen: {U.chosen(only, name) == False{} : Bool}
  for +same: {String.eq(hash, Mv.hash.of(Mv.at(base, path))) == True{} : Bool}
  {Mv.moves(Mv.Held{path, to, old} <> tl, now, base, only) == Mv.moves(tl, now, base, only) : List<&2, Mv.Shift>}

# LAW: a line naming what a member with no name goes by moves as a hash does
law nameless_as_before:
  for +path: String
  for +old: String
  for +tl: List<&2, Mv.Held>
  for +now: List<&2, Mv.Held>
  for +base: List<&2, Mv.Held>
  for +only: String
  {Mv.moves(Mv.Held{path, "", old} <> tl, now, base, only)
    == Mv.move.found(Mv.at(now, path), Mv.hash.of(Mv.at(base, path)), old, only, Mv.moves(tl, now, base, only))
    : List<&2, Mv.Shift>}

# LAW: a name the lock records for a member under a `publish-as` it has no
# longer is one a line may name, moved to the name the member goes by now
law lock_name_moves:
  for +nv: String
  for +hash: String
  for +tl: List<&2, L.Name>
  for +packs: List<&2, Mv.Held>
  for +rec: List<&2, String>
  for +nvs: List<&2, Mv.Held>
  for +path: String
  for at: {Mv.path.of(Mv.by.hash(packs, hash)) == path : String}
  for +member: {String.is_empty(path) == False{} : Bool}
  for +gone: {Mv.among(rec, nv) == False{} : Bool}
  for +renamed: {String.eq(Named.hub.part(Mv.hash.of(Mv.at(nvs, path))), Named.hub.part(nv)) == False{} : Bool}
  {Mv.named.locked(L.Name{nv, hash} <> tl, packs, rec, nvs)
    == Mv.Held{path, Mv.hash.of(Mv.at(nvs, path)), nv} <> Mv.named.locked(tl, packs, rec, nvs) : List<&2, Mv.Held>}

# LAW: unless the ledger still records it
law recorded_name_stays:
  for +nv: String
  for +hash: String
  for +tl: List<&2, L.Name>
  for +packs: List<&2, Mv.Held>
  for +rec: List<&2, String>
  for +nvs: List<&2, Mv.Held>
  for +still: {Mv.among(rec, nv) == True{} : Bool}
  {Mv.named.locked(L.Name{nv, hash} <> tl, packs, rec, nvs) == Mv.named.locked(tl, packs, rec, nvs)
    : List<&2, Mv.Held>}

# LAW: one under the `publish-as` the member has now is left to the lines
law present_name_left_to_lines:
  for +nv: String
  for +hash: String
  for +tl: List<&2, L.Name>
  for +packs: List<&2, Mv.Held>
  for +rec: List<&2, String>
  for +nvs: List<&2, Mv.Held>
  for +same: {String.eq(Named.hub.part(Mv.hash.of(Mv.at(nvs, Mv.path.of(Mv.by.hash(packs, hash))))),
    Named.hub.part(nv)) == True{} : Bool}
  {Mv.named.locked(L.Name{nv, hash} <> tl, packs, rec, nvs) == Mv.named.locked(tl, packs, rec, nvs)
    : List<&2, Mv.Held>}

# LAW: a member is published under a name part when the name it goes by has it
law publisher_found:
  for +path: String
  for +name: String
  for +nv: String
  for +tl: List<&2, Mv.Held>
  for +part: String
  for +hit: {String.eq(Named.hub.part(nv), part) == True{} : Bool}
  {Mv.publisher(Mv.Held{path, name, nv} <> tl, part) == Some{Mv.Held{path, name, nv}} : Maybe<&2, Mv.Held>}

# LAW: and another is looked for further on
law publisher_later:
  for +path: String
  for +name: String
  for +nv: String
  for +tl: List<&2, Mv.Held>
  for +part: String
  for +miss: {String.eq(Named.hub.part(nv), part) == False{} : Bool}
  {Mv.publisher(Mv.Held{path, name, nv} <> tl, part) == Mv.publisher(tl, part) : Maybe<&2, Mv.Held>}

# LAW: an imported name with a member's `publish-as`, not judged yet, moves to
# the name the member goes by, whatever its version
law stray_moves:
  for +nv: String
  for +tl: List<&2, String>
  for +seen: List<&2, String>
  for +nvs: List<&2, Mv.Held>
  for +dir: String
  for +name: String
  for +to: String
  for +new: {Mv.among(seen, nv) == False{} : Bool}
  for found: {Mv.publisher(nvs, Named.hub.part(nv)) == Some{Mv.Held{dir, name, to}} : Maybe<&2, Mv.Held>}
  {Mv.strays(nv <> tl, seen, nvs) == Mv.Held{dir, to, nv} <> Mv.strays(tl, nv <> seen, nvs) : List<&2, Mv.Held>}

# LAW: a name no member publishes under is from outside, and stays
law outside_name_stays:
  for +nv: String
  for +tl: List<&2, String>
  for +seen: List<&2, String>
  for +nvs: List<&2, Mv.Held>
  for +new: {Mv.among(seen, nv) == False{} : Bool}
  for none: {Mv.publisher(nvs, Named.hub.part(nv)) == None{} : Maybe<&2, Mv.Held>}
  {Mv.strays(nv <> tl, seen, nvs) == Mv.strays(tl, nv <> seen, nvs) : List<&2, Mv.Held>}

# LAW: and one judged already, or recorded, is passed over
law judged_name_passed:
  for +nv: String
  for +tl: List<&2, String>
  for +seen: List<&2, String>
  for +nvs: List<&2, Mv.Held>
  for +known: {Mv.among(seen, nv) == True{} : Bool}
  {Mv.strays(nv <> tl, seen, nvs) == Mv.strays(tl, seen, nvs) : List<&2, Mv.Held>}

# LAW: the names that move are the lock's for a member that changed
# `publish-as`, and those the files import that neither are these nor recorded
law names_of_all:
  for +lock: String
  for +ds: List<&2, M.Dep>
  for +files: List<&2, K.Source>
  {Mv.names.all(lock, ds, files)
    == List.append(&2, Mv.Held, Mv.names.old(lock, ds),
      Mv.strays(Mv.written(Mv.nvs(ds), files),
        List.append(&2, String, Mv.spelled(Mv.names.old(lock, ds)), Mv.recorded(ds)), Mv.nvs(ds)))
    : List<&2, Mv.Held>}

# LAW: the names are those the project's own files import
law written_read:
  for +hd: Mv.Held
  for +more: List<&2, Mv.Held>
  for +files: List<&2, K.Source>
  {Mv.written(hd <> more, files) == L.kids.named(Mv.texts.files(Mv.own(files))) : List<&2, String>}

# LAW: with no member that has a name no file is read for one
law nameless_reads_nothing:
  for +files: List<&2, K.Source>
  {Mv.written([], files) == [] : List<&2, String>}

# LAW: a file under `.ez/` stops no lock
law laid_stops_no_lock:
  for +lock: String
  for +ledger: Maybe<&2, Book.Book>
  for +at: String
  for +text: String
  for +tl: List<&2, K.Source>
  for +under: {String.starts_with(at, ".ez/") == True{} : Bool}
  {Mv.stale.in(lock, ledger, K.Source{at, text} <> tl) == Mv.stale.in(lock, ledger, tl) : String}

# LAW: nor adds to what an upgrade moves
law laid_moves_nothing:
  for +lock: String
  for +ledger: Maybe<&2, Book.Book>
  for +at: String
  for +text: String
  for +tl: List<&2, K.Source>
  for +under: {String.starts_with(at, ".ez/") == True{} : Bool}
  {Mv.old.of(lock, ledger, K.Source{at, text} <> tl) == Mv.old.of(lock, ledger, tl) : List<&2, Mv.Held>}

# LAW: and is left as it is
law laid_left:
  for +ss: List<&2, U.Swap>
  for +at: String
  for +text: String
  for +tl: List<&2, K.Source>
  for +under: {String.starts_with(at, ".ez/") == True{} : Bool}
  {Mv.rewrite(ss, K.Source{at, text} <> tl) == K.Source{at, text} <> Mv.rewrite(ss, tl) : List<&2, K.Source>}

# LAW: with nothing written for it
law laid_not_written:
  for +ss: List<&2, U.Swap>
  for +at: String
  for +text: String
  for +tl: List<&2, K.Source>
  for +under: {String.starts_with(at, ".ez/") == True{} : Bool}
  {Mv.edits(ss, K.Source{at, text} <> tl) == Mv.edits(ss, tl) : List<&2, LP.Effect>}

# LAW: a lock refused while a line is stale says which upgrade moves it, and
# does what it did
law refusal_names_the_upgrade:
  for +book: Book.Book
  for +spec: W.Spec
  for +fs: List<&2, J.Found>
  for +lock: String
  for +world: LW.World
  for +es: List<&2, LP.Effect>
  for +why: String
  for +stale: {String.is_empty(Mv.stale.world(lock, world)) == False{} : Bool}
  {UUp.left.why(UUp.Back{book, spec, fs, lock}, world, LP.Plan{es, LP.Refused{why}})
    == LP.Plan{es, LP.Refused{Mv.stale.world(lock, world)}} : LP.Plan}

# LAW: with none stale the planner's reason stands
law refusal_stands:
  for +back: UUp.Back
  for +world: LW.World
  for +es: List<&2, LP.Effect>
  for +why: String
  for +none: {UUp.why.stale(back, world) == "" : String}
  {UUp.left.why(back, world, LP.Plan{es, LP.Refused{why}}) == LP.Plan{es, LP.Refused{why}} : LP.Plan}

# LAW: and a lock that succeeds is untouched
law success_stands:
  for +back: UUp.Back
  for +world: LW.World
  for +es: List<&2, LP.Effect>
  {UUp.left.why(back, world, LP.Plan{es, LP.Success{}}) == LP.Plan{es, LP.Success{}} : LP.Plan}

# LAW: an upgrade's plan is judged so
law upgrade_refusal_judged:
  for +w2: LW.World
  for +eds: List<&2, LP.Effect>
  for +back: UUp.Back
  {UUp.plan.up(UUp.Up{w2, eds}, back)
    == UUp.left.why(back, w2,
      UUp.edits.put(LP.refuses(w2), eds, UUp.plan.back(LP.plan(w2), UUp.writes(back, LP.ledger.next(w2))))) : LP.Plan}

# LAW: a hub package's version kept under a name of its own is recorded
law hub_dep_recorded:
  for +name: String
  for +hash: String
  for +entry: String
  for +nv: String
  for +tl: List<&2, M.Dep>
  {Mv.among(Mv.recorded(M.Dep{name, hash, entry, M.Hub{nv}} <> tl), nv) == True{} : Bool}

# LAW: and so is the name a member goes by
law member_recorded:
  for +name: String
  for +hash: String
  for +entry: String
  for +path: String
  for +nv: String
  for +tl: List<&2, M.Dep>
  {Mv.among(Mv.recorded(M.Dep{name, hash, entry, M.Member{path, nv}} <> tl), nv) == True{} : Bool}

# LAW: a member goes by the name the joint ledger records for its directory
law member_goes_by:
  for +name: String
  for +hash: String
  for +entry: String
  for +path: String
  for +nv: String
  for +tl: List<&2, M.Dep>
  for +named: {String.is_empty(nv) == False{} : Bool}
  {Mv.nvs(M.Dep{name, hash, entry, M.Member{path, nv}} <> tl) == Mv.Held{path, "", nv} <> Mv.nvs(tl)
    : List<&2, Mv.Held>}

# LAW: a hash a line may name moves to the name its member goes by
law hash_aimed:
  for +path: String
  for +name: String
  for +hash: String
  for +tl: List<&2, Mv.Held>
  for +nvs: List<&2, Mv.Held>
  {Mv.aim(Mv.Held{path, name, hash} <> tl, nvs) == Mv.Held{path, Mv.hash.of(Mv.at(nvs, path)), hash} <> Mv.aim(tl, nvs)
    : List<&2, Mv.Held>}

# LAW: an upgrade's lines may name the hashes the lock records, the hashes the
# members have, and the names that move
law old_of_all:
  for +lock: String
  for +ledger: Maybe<&2, Book.Book>
  for +files: List<&2, K.Source>
  {Mv.old.of(lock, ledger, files)
    == List.append(&2, Mv.Held,
      Mv.used(
        Mv.imported(Mv.idle.swaps(Mv.aim(List.append(&2, Mv.Held, Mv.locked(lock), Mv.now.ledger(ledger)),
          Mv.nvs(Mv.deps.ledger(ledger)))), Mv.own(files)),
        Mv.aim(List.append(&2, Mv.Held, Mv.locked(lock), Mv.now.ledger(ledger)), Mv.nvs(Mv.deps.ledger(ledger)))),
      Mv.names.all(lock, Mv.deps.ledger(ledger), files)) : List<&2, Mv.Held>}

# LAW: a named member's hashes all count once some file imports one
law imported_counts:
  for +hs: List<&2, Mv.Held>
  {Mv.used(True{}, hs) == hs : List<&2, Mv.Held>}

# LAW: with none imported, only the named members' are left out
law nameless_always_counts:
  for +path: String
  for +hash: String
  for +tl: List<&2, Mv.Held>
  {Mv.used(False{}, Mv.Held{path, "", hash} <> tl) == Mv.Held{path, "", hash} <> Mv.used(False{}, tl)
    : List<&2, Mv.Held>}

# LAW: a file with a line naming one is found
law import_found:
  for +sw: U.Swap
  for +more: List<&2, U.Swap>
  for +at: String
  for +text: String
  for +tl: List<&2, K.Source>
  for +line: {String.eq(U.reimport.many(sw <> more, text), text) == False{} : Bool}
  {Mv.imported(sw <> more, K.Source{at, text} <> tl) == True{} : Bool}

# LAW: whichever file it is
law import_found_later:
  for +sw: U.Swap
  for +more: List<&2, U.Swap>
  for +at: String
  for +text: String
  for +tl: List<&2, K.Source>
  for +later: {Mv.imported(sw <> more, tl) == True{} : Bool}
  {Mv.imported(sw <> more, K.Source{at, text} <> tl) == True{} : Bool}

# LAW: a plain lock judges the committed lines against the hashes and the
# LAW: a plain lock judges the committed lines against the hashes and the
# names that move, each member as it is now
law plain_reads_names:
  for +lock: String
  for +ledger: Maybe<&2, Book.Book>
  for +files: List<&2, K.Source>
  {Mv.moved(lock, ledger, files)
    == Mv.moves(List.append(&2, Mv.Held, Mv.locked(lock), Mv.names.all(lock, Mv.deps.ledger(ledger), files)),
      Mv.now.ledger(ledger), Mv.now.ledger(ledger), "") : List<&2, Mv.Shift>}

# LAW: a refusal calls a name a name
law says_name:
  for +old: String
  for +at: {String.contains(old, "@") == True{} : Bool}
  {Mv.stale.by(old) == "as " ++ old : String}

# LAW: and a hash a hash
law says_hash:
  for +old: String
  for +no: {String.contains(old, "@") == False{} : Bool}
  {Mv.stale.by(old) == "by " ++ old ++ ", the hash the lock records for it" : String}
