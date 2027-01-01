# versions/said: the note about packages there at more than one version
# (versions/versions.bend), for each command that ends with it. `ez lock`, with
# or without `--upgrade`, `ez add` and `ez remove` say it when they write a
# lock that is not the one that was there, since that is when a version came
# or went, and only of the packages the project can move (`V.movable`). `ez
# doctor`, which is asked what state the project is in, says it every time and
# of all of them. `ez tree` shows both versions and what brings each in, so it
# has nothing to add.
#
# Each interpreter runs its command's plan with the note said last (`V.with`),
# which changes neither what the plan writes nor how it ends.
import Base
import ../doctor/kept.bend as Kept
import ../doctor/world.bend as DW
import ../lock/along.bend as Al
import ../lock/book.bend as Book
import ../lock/heard.bend as H
import ../lock/lock.bend as L
import ../lock/plan.bend as P
import ../lock/world.bend as W
import ../pkg/path.bend as Path
import ../relock/relock.bend as R
import ../ws/relock.bend as Rel
import ../ws/rounds.bend as Rd
import ../ws/up.bend as U
import ./beside.bend as B
import ./versions.bend as V

# the text of the lock being rewritten, "" when it was not read
def held.text(held: Maybe<&2, H.Held>) -> String:
  match held:
    case None{}:
      ""
    case Some{lock}:
      H.Held{text, _tables, _parsed} = lock
      text

# after `ez lock`, over the World it planned on, which at a workspace root is
# the joint ledger's
def lock(held: Maybe<&2, H.Held>, back: U.Back, +world: W.World, pl: P.Plan) -> List<&2, String>:
  V.noted(held.text(held), P.lockfile(), U.plans.on(back, world), pl)

# the plan `ez lock` runs: its own (`U.ran`), and the note
def locked(held: Maybe<&2, H.Held>, +back: U.Back, +world: W.World, pl: P.Plan) -> P.Plan:
  +now = U.ran(back, pl, world)
  V.with(now, lock(held, back, world, now))

# `lock`, over the World made of what was kept
def lock.kept(kp: U.Kept, held: Maybe<&2, H.Held>, back: U.Back, +world: W.World, pl: P.Plan) -> List<&2, String>:
  V.noted(held.text(held), P.lockfile(), U.plans.kept(kp, back, world), pl)

# `locked`, from what was kept (laws/WorkspaceUpgradeKeptOnce.bend)
def locked.kept(+kp: U.Kept, held: Maybe<&2, H.Held>, +back: U.Back, +world: W.World, pl: P.Plan) -> P.Plan:
  +now = U.ran.kept(kp, back, pl, world)
  V.with(now, lock.kept(kp, held, back, world, now))

# after an upgrade that took a package along, over the World it leaves, which
# its lock was made on (lock/along.bend)
def left(held: Maybe<&2, H.Held>, +only: String, +now: W.World, pl: P.Plan) -> List<&2, String>:
  V.left.wrote(P.put.plan(pl, P.lockfile()), held.text(held), now, only)

# the plan `ez lock` runs once it can take nothing more along, by what the
# lock is of
def ended(
  from: Al.From,
  held: Maybe<&2, H.Held>,
  +back: U.Back,
  +world: W.World,
  +pl: P.Plan
) -> P.Plan:
  match from:
    case Al.Plain{}:
      locked(held, back, world, pl)
    case Al.Upgraded{uback, +uworld}:
      +now = Al.plan.of(R.refuses(pl), Al.Upgraded{uback, uworld}, world, pl)
      V.with(now, left(held, W.args.only(uworld), world, now))

# `ended`, from what was kept
def ended.kept(
  kp: U.Kept,
  from: Al.From,
  held: Maybe<&2, H.Held>,
  +back: U.Back,
  +world: W.World,
  +pl: P.Plan
) -> P.Plan:
  match from:
    case Al.Plain{}:
      locked.kept(kp, held, back, world, pl)
    case Al.Upgraded{uback, uworld}:
      ended(Al.Upgraded{uback, uworld}, held, back, world, pl)

# where the lock `ez add` and `ez remove` write is: beside ez.toml, or, in a
# workspace, at its root
def path(ws: Rel.Ws) -> String:
  match ws:
    case Rel.Own{}:
      P.lockfile()
    case Rel.Inside{root}:
      Path.join(Rel.rooted.at(root), P.lockfile())

# after a command whose lock is this one, written at `path` over `was`
def relock(lk: Rel.Lock, was: String, +path: String, pl: P.Plan) -> List<&2, String>:
  match lk:
    case Rel.Lock{_back, +world}:
      V.noted(was, path, world, pl)
    case Rel.Stop{_why}:
      []

# after `ez add`, from where it stands when its plan is made
def add(at: Rd.At, ws: Rel.Ws, was: String, pl: P.Plan) -> List<&2, String>:
  match at:
    case Rd.Open{_world, _next}:
      []
    case Rd.Locking{_edit, _moves, _hash, lk}:
      relock(lk, was, path(ws), pl)

# the plan `ez add` runs, over a lock that holds `was`
def added(ws: Rel.Ws, at: Rd.At, was: String, +pl: P.Plan) -> P.Plan:
  V.with(pl, add(at, ws, was, pl))

# after `ez remove`, from where it stands when its plan is made
def remove(at: Rd.Left, ws: Rel.Ws, was: String, pl: P.Plan) -> List<&2, String>:
  match at:
    case Rd.Refused{_plan}:
      []
    case Rd.Relocking{_edit, lk}:
      relock(lk, was, path(ws), pl)

# the plan `ez remove` runs, over a lock that holds `was`
def removed(ws: Rel.Ws, at: Rd.Left, was: String, +pl: P.Plan) -> P.Plan:
  V.with(pl, remove(at, ws, was, pl))

# ---------------------------------------------------------------------------
# `ez doctor`

# over the World doctor puts to the lock planner, and the names the lock there
# is records
def relocked(locked: List<&2, L.Name>, hw: H.World) -> List<&2, String>:
  H.World{_args, ledger, listing, _names, _read, hs, _ups} = hw
  +led = DW.read.of(ledger)
  +ns = V.known(L.ledger.names(led), locked)
  List.append(&2, String,
    V.lines(V.doubles(V.versions(ns, P.listing.files(listing), _u => H.scan(hs)), led, ns, None{}), V.naming(led, ns)),
    B.lines(B.all(V.deps(led))))

# over the sources git listed
def doctor.listing(
  listing: W.Listing,
  ledger: Maybe<&2, Book.Book>,
  +lock: Kept.Lock,
  +ks: List<&2, Kept.Reply>
) -> List<&2, String>:
  match listing:
    case W.Unlisted{_why}:
      []
    case W.Listed{fs}:
      relocked(Kept.lock.names(lock), Kept.relock(ledger, lock, ks, fs))

# and as they were heard
def doctor.heard(
  got: DW.Heard,
  ledger: Maybe<&2, Book.Book>,
  +lock: Kept.Lock,
  +ks: List<&2, Kept.Reply>
) -> List<&2, String>:
  match got:
    case DW.Open{}:
      []
    case DW.Heard{answer}:
      match answer:
        case DW.Listed{listing}:
          doctor.listing(listing, ledger, lock, ks)
        case _:
          []

# after `ez doctor`, over everything it read
def doctor(kw: Kept.World) -> List<&2, String>:
  Kept.World{_cc, _lib, ledger, lock, +ks} = kw
  doctor.heard(DW.heard(Kept.replies(ks), DW.Sources{}), ledger, lock, ks)

# the plan `ez doctor` runs
def doctored(kw: Kept.World, pl: P.Plan) -> P.Plan:
  V.with(pl, doctor(kw))
