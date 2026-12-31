# In a workspace, `ez remove` refuses, and writes nothing, while a `.bend`
# file of the package it runs in still imports what it removes, by hash or by
# name, whoever else records it. What it removes is what was named for that
# package before the remove and is not after it, where named is as `ez doctor`
# counts it (laws/WorkspaceDoctorPerMember.bend): by the package's ledger, or
# as a name a member is imported by. So a dependency on another member is
# removed from under an import of its hash, and not from under an import of
# the name it publishes, which needs no section. A file is the package's own
# as doctor counts it too, and what only other packages import refuses
# nothing. A remove that succeeds leaves the package no import that doctor
# calls unnamed and did not before. That is stated over the members as the
# command found them and as its own plan leaves them; that the ledgers it
# writes read back as the latter, and that taking a shared entry back with the
# root's ledger (ws/folded.bend) keeps it so, is not part of this law. The
# refusal names the first three files and counts the rest.
import Base
import ../src/lock/plan.bend as P
import ../src/lock/world.bend as W
import ../src/lock/book.bend as Book
import ../src/relock/relock.bend as R
import ../src/doctor/plan.bend as DP
import ../src/ledger/manifest.bend as M
import ../src/remove/plan.bend as RP
import ../src/remove/relock.bend as RR
import ../src/ws/joint.bend as J
import ../src/ws/doctor.bend as Doc
import ../src/ws/still.bend as Still
import ../src/ws/relock.bend as Rel
import ../src/ws/rounds.bend as Rd

# whether no file of the package in `rel` imports anything removed
def clean(
  +rel: List<&2, String>,
  +dirs: List<&2, List<&2, String>>,
  +removed: List<&2, String>,
  fs: List<&2, W.Source>
) -> Bool:
  match fs:
    case []:
      True{}
    case W.Source{+at, text} <> tl:
      rest = clean(rel, dirs, removed, tl)
      Bool.and(
        Bool.or(Bool.not(Doc.own.at(rel, dirs, at)),
          List.is_empty(&2, String, Still.among(removed, DP.imports([W.Source{at, text}])))),
        rest)

# LAW: what a remove takes from a package is what doctor counted as named for
# it before and does not after
law still_removed:
  for +was: List<&2, J.Member>
  for +now: List<&2, J.Member>
  for +rel: List<&2, String>
  {Still.gone(J.Read{was}, J.Read{now}, rel)
    == DP.missing(Doc.named(Still.ledger(was, rel), Doc.nvs.of(was)),
      Doc.named(Still.ledger(now, rel), Doc.nvs.of(now))) : List<&2, String>}

# LAW: and doctor's unnamed imports are those not named so
law still_doctor_counts:
  for +hs: List<&2, String>
  for +ds: List<&2, M.Dep>
  for +nvs: List<&2, String>
  {Doc.drift(hs, ds, nvs)
    == List.append(&2, String, DP.unrecorded(Doc.unnamed(hs, ds, nvs)), DP.unused(ds, hs)) : List<&2, String>}

# LAW: the lines are over the members as the command found them and as its own
# plan leaves them
law still_over_both:
  for at0: String
  for +rel: List<&2, String>
  for +book: Book.Book
  for +fs: List<&2, J.Found>
  for +listing: W.Listing
  for lock: String
  for +rw: RP.World
  {Rel.remove.still(Rel.Rooted{at0, rel, book, fs, listing, lock}, rw)
    == Still.of.listed(listing, J.resolved(book, fs, J.files(listing)),
      Rel.remove.read(Rel.ledgers(Rel.Rooted{at0, rel, book, fs, listing, lock},
        Rel.remove.edit(Rel.Rooted{at0, rel, book, fs, listing, lock}, rw), RP.left(rw), RR.ledger.was(rw)),
        J.files(listing)), rel) : List<&2, String>}

# LAW: a file of the package that imports something removed is reported,
# wherever git lists it
law still_file:
  for +was: J.Read
  for +now: J.Read
  for +rel: List<&2, String>
  for +pre: List<&2, W.Source>
  for +at: String
  for +text: String
  for +post: List<&2, W.Source>
  for +item: String
  for own: {Doc.own.at(rel, Still.dirs(now), at) == True{} : Bool}
  for imp: {DP.has(DP.imports([W.Source{at, text}]), item) == True{} : Bool}
  for out: {DP.has(Still.gone(was, now, rel), item) == True{} : Bool}
  {List.is_empty(&2, String, Still.of.listed(
    W.Listed{List.append(&2, W.Source, pre, W.Source{at, text} <> post)}, was, now, rel)) == False{} : Bool}

# LAW: what only files of other packages import is not reported
law still_only_own:
  for +was: J.Read
  for +now: J.Read
  for +rel: List<&2, String>
  for +fs: List<&2, W.Source>
  for ok: {clean(rel, Still.dirs(now), Still.gone(was, now, rel), fs) == True{} : Bool}
  {Still.of.listed(W.Listed{fs}, was, now, rel) == [] : List<&2, String>}

# LAW: with no file reported, every import of the package that doctor would
# call unnamed once the remove is done, it called so before
law still_no_new_drift:
  for +was: List<&2, J.Member>
  for +now: List<&2, J.Member>
  for +rel: List<&2, String>
  for +fs: List<&2, W.Source>
  for +item: String
  for +quiet: {List.is_empty(&2, String, Still.of.listed(W.Listed{fs}, J.Read{was}, J.Read{now}, rel)) == True{} : Bool}
  for +after: {DP.has(Doc.unnamed(DP.imports(Doc.own.files(rel, Still.dirs(J.Read{now}), fs)),
    Still.ledger(now, rel), Doc.nvs.of(now)), item) == True{} : Bool}
  {DP.has(Doc.unnamed(DP.imports(Doc.own.files(rel, Still.dirs(J.Read{now}), fs)),
    Still.ledger(was, rel), Doc.nvs.of(was)), item) == True{} : Bool}

# LAW: so an `ez remove` that succeeds adds none
law remove_adds_no_drift:
  for at0: String
  for +rel: List<&2, String>
  for +book: Book.Book
  for +found: List<&2, J.Found>
  for +fs: List<&2, W.Source>
  for lock: String
  for +rw: RP.World
  for here: String
  for listing: W.Listing
  for locks: List<&2, W.Reply>
  for +was: List<&2, J.Member>
  for +now: List<&2, J.Member>
  for +item: String
  for e1: {J.resolved(book, found, J.files(W.Listed{fs})) == J.Read{was} : J.Read}
  for e2: {Rel.remove.read(Rel.ledgers(Rel.Rooted{at0, rel, book, found, W.Listed{fs}, lock},
    Rel.remove.edit(Rel.Rooted{at0, rel, book, found, W.Listed{fs}, lock}, rw), RP.left(rw), RR.ledger.was(rw)),
    J.files(W.Listed{fs})) == J.Read{now} : J.Read}
  for ok: {R.refuses(Rel.remove.plan(Rel.Rooted{at0, rel, book, found, W.Listed{fs}, lock},
    RR.World{rw, here, listing, locks})) == False{} : Bool}
  for +after: {DP.has(Doc.unnamed(DP.imports(Doc.own.files(rel, Still.dirs(J.Read{now}), fs)),
    Still.ledger(now, rel), Doc.nvs.of(now)), item) == True{} : Bool}
  {DP.has(Doc.unnamed(DP.imports(Doc.own.files(rel, Still.dirs(J.Read{now}), fs)),
    Still.ledger(was, rel), Doc.nvs.of(was)), item) == True{} : Bool}

# LAW: up to three files are each named
law still_few:
  for +a: String
  for +b: String
  for +c: String
  {Still.why([a, b, c]) == Still.joined([a, b, c]) : String}

# LAW: past three, the first three are, and the rest counted
law still_many:
  for +a: String
  for +b: String
  for +c: String
  for +d: String
  for +tl: List<&2, String>
  {Still.why(a <> b <> c <> d <> tl)
    == Still.joined([a, b, c, "ez: and " ++ Nat.show(List.length(&2, String, d <> tl)) ++ " more"]) : String}

# LAW: while a file is reported, `ez remove` refuses
law still_refuses:
  for +root: Rel.Rooted
  for +w: RR.World
  for s: {List.is_empty(&2, String, Rel.remove.still(root, RR.remove(w))) == False{} : Bool}
  {R.refuses(Rel.remove.plan(root, w)) == True{} : Bool}

# LAW: and writes, lays and removes nothing
law still_writes_nothing:
  for +root: Rel.Rooted
  for +w: RR.World
  for s: {List.is_empty(&2, String, Rel.remove.still(root, RR.remove(w))) == False{} : Bool}
  {P.writes(Rel.remove.plan(root, w)) == False{} : Bool}

# LAW: and asks nothing first
law still_asks_nothing:
  for +root: Rel.Rooted
  for +w: RR.World
  for s: {List.is_empty(&2, String, Rel.remove.still(root, RR.remove(w))) == False{} : Bool}
  {Rel.remove.next(Rel.Inside{root}, w) == RR.Planned{Rel.remove.plan(root, w)} : RR.Next}

# LAW: nor in the rounds the interpreter goes, which end on that plan
law still_round:
  for +root: Rel.Rooted
  for +w: RR.World
  for s: {List.is_empty(&2, String, Rel.remove.still(root, RR.remove(w))) == False{} : Bool}
  {Rd.left.round(Rel.Inside{root}, Rd.left(Rel.Inside{root}, w)) == RR.Planned{Rel.remove.plan(root, w)} : RR.Next}

# LAW: with no file to report, the plan is the remove and the root's lock
law still_clean:
  for +root: Rel.Rooted
  for +w: RR.World
  for s: {List.is_empty(&2, String, Rel.remove.still(root, RR.remove(w))) == True{} : Bool}
  {Rel.remove.plan(root, w) == Rel.remove.joined(root, w) : P.Plan}
