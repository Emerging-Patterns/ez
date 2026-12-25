# proofs of laws/AddRemoveRelock.bend
import Base
import ../src/relock/relock.bend as R
import ../src/lock/plan.bend as P
import ../src/lock/book.bend as Book
import ../src/lock/asks.bend as Asks
import ../src/add/world.bend as A
import ../src/add/plan.bend as AP
import ../src/add/relock.bend as AR
import ../src/remove/plan.bend as RP
import ../src/remove/relock.bend as RR
import ../laws/AddRemoveRelock.bend as Laws
import ./lemmas/AddPlanEffects.bend as M1
import ./lemmas/RoundsAskSomething.bend as M2
import ./lemmas/PlainLockAnswered.bend as M3

# ---------------------------------------------------------------------------
# laws/AddRemoveRelock.bend and laws/AddNotesUnlockedPackage.bend: the add
# and the lock as one plan

def Laws.add_runs_add_then_lock(w, ok):
  match w:
    case AR.World{+a, +listing, +locks}:
      M1.join_effects(AP.command(a), AR.lock(AR.World{a, listing, locks}),
        List.append(&2, P.Effect, AR.moves(AR.World{a, listing, locks}), AR.notes(AR.World{a, listing, locks})),
        AR.tail(), ok)

def Laws.add_locks_what_it_writes(w, text, put):
  match w:
    case AR.World{+a, _listing, _locks}:
      %Equal.sym(P.Wrote, P.put.plan(AP.command(a), "ez.toml"), P.Put{text}, put)
        : {R.ledger.of(_, AR.left(a), A.ledger(a)) == Some{Asks.book(text, AR.left(a))} : Maybe<&2, Book.Book>}
      {==}

def Laws.add_locks_moved_files(_a, _listing, _locks):
  {==}

def Laws.add_relock_is_plain(w):
  match w:
    case AR.World{_a, _listing, _locks}:
      {==}

def Laws.add_refuses_with_lock(w, r):
  match w:
    case AR.World{+a, +listing, +locks}:
      M1.join_refuses_lock(AP.command(a), AR.lock(AR.World{a, listing, locks}),
        List.append(&2, P.Effect, AR.moves(AR.World{a, listing, locks}), AR.notes(AR.World{a, listing, locks})),
        AR.tail(), r)

# ---------------------------------------------------------------------------
# laws/AddRemoveRelock.bend: the remove and the lock as one plan

def Laws.remove_runs_remove_then_lock(w, ok):
  match w:
    case RR.World{+r, +here, +listing, +locks}:
      M1.join_effects(RP.plan(r), RR.lock(RR.World{r, here, listing, locks}), [], RR.tail(), ok)

def Laws.remove_locks_what_it_writes(w, text, put):
  match w:
    case RR.World{+r, +here, _listing, _locks}:
      %Equal.sym(P.Wrote, P.put.plan(RP.plan(r), "ez.toml"), P.Put{text}, put)
        : {R.ledger.of(_, RP.left(r), RR.ledger.was(r)) == Some{Asks.book(text, RP.left(r))} : Maybe<&2, Book.Book>}
      {==}

def Laws.remove_relock_is_plain(w):
  match w:
    case RR.World{_r, _here, _listing, _locks}:
      {==}

def Laws.remove_refuses_with_lock(w, r):
  match w:
    case RR.World{+rm, +here, +listing, +locks}:
      M1.join_refuses_lock(RP.plan(rm), RR.lock(RR.World{rm, here, listing, locks}), [],
        RR.tail(), r)

# ---------------------------------------------------------------------------
# a round of questions for the lock is never empty

def Laws.add_asks_something(w, _asks, round):
  %round : {M2.add.idle(_) == False{} : Bool}
  M2.add_next(AP.next(AR.add(w)), w)

def Laws.remove_asks_something(w, _asks, round):
  %round : {M2.remove.idle(_) == False{} : Bool}
  M2.remove_made(R.refuses(RP.plan(RR.remove(w))), w)

# ---------------------------------------------------------------------------
# an open ask refuses the lock, and so the command

def Laws.add_refuses_open_ask(w, left):
  Laws.add_refuses_with_lock(w, M3.plain_open(AR.lock.world(w), Laws.add_relock_is_plain(w), left))

def Laws.remove_refuses_open_ask(w, left):
  Laws.remove_refuses_with_lock(w, M3.plain_open(RR.lock.world(w), Laws.remove_relock_is_plain(w), left))
