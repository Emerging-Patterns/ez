# `ez publish` refuses while `ez lock` would refuse or change the lock: what
# was checked in the tree is then not what the package imports. Once git
# tracks every file of the package it puts the lock to what `ez doctor` says
# of it, and a line that says something is wrong ends the command with that
# line, before anything is asked of the hub or sent. In a workspace it is the
# root's lock against the ledgers of the root and every member, whichever
# member is published.
#
# This guarantee is proved over the plan `ez publish` runs
# (`src/pub/plan.bend`): it asks the hub nothing, sends nothing and does not
# succeed on a World whose lock was not judged fit (`pub_unfit_goes_nowhere`).
# The judgement is `ez doctor`'s two lines about the lock, what it amounts to
# and whether `ez lock` would write it as it is (`judged_is_doctors`), with a
# line for a workspace whose ledgers cannot be joined (`unjoined_is_wrong`), and a
# World is fit when none of them is wrong (`wrong_lines_are_wrong_notes`);
# laws/DoctorJudgesLock.bend is what those lines say. Trusted in
# src/ez/app.bend: that the interpreter reads the root as `ez doctor` does,
# runs its loop over it, and hands the planner the wrong lines.
import Base
import ../src/pub/world.bend as PW
import ../src/pub/plan.bend as PP
import ../src/doctor/world.bend as DW
import ../src/doctor/plan.bend as DP
import ../src/doctor/kept.bend as Kept
import ../src/lock/book.bend as Book
import ../src/ws/joint.bend as J
import ../src/ws/doctor.bend as WD

# LAW: on a World whose lock is not fit, `ez publish` asks the hub nothing,
# sends nothing and does not succeed
law pub_unfit_asks_no_hub:
  for +w: PW.World
  for e: {PP.fit(w) == False{} : Bool}
  {PP.asks.hub(w) == False{} : Bool}

# LAW: and it never gets as far as the upload
law pub_unfit_sends_nothing:
  for +w: PW.World
  for e: {PP.fit(w) == False{} : Bool}
  {PP.sends(w) == False{} : Bool}

# LAW: and refuses
law pub_unfit_refuses:
  for +w: PW.World
  for e: {PP.fit(w) == False{} : Bool}
  {PP.succeeds(w) == False{} : Bool}

# LAW: what the interpreter judges is what `ez doctor` says of the lock: the
# line for what it amounts to, and the line for whether `ez lock` would write
# it as it is
law judged_is_doctors:
  for +kw: Kept.World
  {Kept.lock.judged(kw) == DP.lock.note(DP.deps.count(DP.ledger.seen(DW.read(Kept.world(kw)))),
      DP.locked.of(DW.lock(Kept.world(kw)))) <> DP.checked(Kept.world(kw)) : List<&2, DP.Note>}

# LAW: a joint ledger that could not be made is a wrong line: `ez lock`
# refuses there
law unjoined_is_wrong:
  for book: Book.Book
  for found: List<&2, J.Found>
  for +why: String
  for e: {String.is_empty(why) == False{} : Bool}
  {DP.wrong(WD.refused(WD.Back{book, found, why})) == True{} : Bool}

# LAW: there is a wrong line exactly when doctor would call one of them a
# problem
law wrong_lines_are_wrong_notes:
  for ns: List<&2, DP.Note>
  {PP.any(Kept.lines.wrong(ns)) == DP.wrong(ns) : Bool}
