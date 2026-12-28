# proofs of laws/LockKeepsWhatItFetched.bend
import Base
import ../src/check/eq.bend as Eq
import ../src/lock/plan.bend as P
import ../src/lock/lock.bend as L
import ../src/lock/world.bend as W
import ../src/lock/up.bend as Up
import ../laws/LockKeepsWhatItFetched.bend as Laws
import ../laws/defs/FetchedTrees.bend as D1
import ./lemmas/LockLaysFetched.bend as M1

# LAW: the lines a person is told lay nothing
law says.lay_none:
  for ss: List<&2, String>
  for +rest: List<&2, P.Effect>
  for +hash: String
  {Laws.laid(P.says.of(ss, rest), hash) == Laws.laid(rest, hash) : Bool}

def says.lay_none(ss, rest, hash):
  match ss:
    case []:
      {==}
    case _h <> t:
      says.lay_none(t, rest, hash)

# LAW: the lock planner judges the answers it reads as one list
law judged_whole:
  for +nx: Up.Next
  for +replies: List<&2, W.Reply>
  {W.judged.of(nx, replies) == W.judge(W.next.origins(nx), W.next.hub(nx), W.replies.of(nx, replies))
    : List<&2, W.Judged>}

def judged_whole(nx, replies):
  +orgs = W.next.origins(nx)
  +hub = W.next.hub(nx)
  +trees = W.laid.replies(Up.next.trees(nx), orgs, hub)
  Equal.sym(List<&2, W.Judged>, W.judge(orgs, hub, List.append(&2, W.Reply, trees, replies)),
    List.append(&2, W.Judged, W.judge(orgs, hub, trees), W.judge(orgs, hub, replies)),
    M1.judge_append(orgs, hub, trees, replies))

# LAW: a lock that is made lays every tree fetched that passed
law made_lays:
  for d: P.Doc
  for +nx: Up.Next
  for +replies: List<&2, W.Reply>
  for +hash: String
  for ok: {P.refuses.doc(d) == False{} : Bool}
  for e: {L.seen.holds(D1.fresh.all(W.next.origins(nx), W.next.hub(nx), W.replies.of(nx, replies)), hash)
    == True{} : Bool}
  {Laws.laid(P.effects(P.made(nx, P.fetched(W.replies.of(nx, replies)), W.judged.of(nx, replies), d)), hash)
    == True{} : Bool}

def made_lays(d, nx, replies, hash, ok, e):
  match d:
    case P.Stop{+why}:
      Eq.bit.absurd2(&2, {Laws.laid(P.effects(P.made(nx, P.fetched(W.replies.of(nx, replies)),
        W.judged.of(nx, replies), P.Stop{why})), hash) == True{} : Bool}, ok)
    case P.Doc{+t}:
      +orgs = W.next.origins(nx)
      +hub = W.next.hub(nx)
      +rs = W.replies.of(nx, replies)
      +tail = P.names.lay(L.names.read(t), P.edits.of(Up.next.edits(nx),
        P.edits.of(Up.edit.sources(Up.next.found(nx), Up.next.swaps(nx)),
          P.drops.of(Up.next.drops(nx), [P.Write{P.lockfile(), t}]))))
      %Equal.sym(List<&2, W.Judged>, W.judged.of(nx, replies), W.judge(orgs, hub, rs),
          judged_whole(nx, replies))
        : {Laws.laid(P.says.of(Up.next.says(nx), P.lays(P.fetched(rs), Up.next.vends(nx), _, tail)), hash)
          == True{} : Bool}
      +lays = P.lays(P.fetched(rs), Up.next.vends(nx), W.judge(orgs, hub, rs), tail)
      Equal.trans(Bool, Laws.laid(P.says.of(Up.next.says(nx), lays), hash), Laws.laid(lays, hash), True{},
        says.lay_none(Up.next.says(nx), lays, hash),
        M1.then.taken(L.seen.holds(D1.fresh.all(orgs, hub, rs), hash), Laws.laid(lays, hash), e,
          M1.lays.fetched(rs, orgs, hub, P.fetched(rs), Up.next.vends(nx), hash, tail,
            M1.among.self(P.fetched(rs)))))

def Laws.lock_lays_what_it_fetched(w, hash, ok, e):
  match w:
    case W.World{+args, +ledger, +listing, +replies, +ups}:
      +nx = W.next(args, ledger, ups)
      made_lays(P.decide(W.Inputs{Up.next.model(nx), Up.next.stop(nx), W.listing.of(nx, listing),
        W.judged.of(nx, replies)}), nx, replies, hash, ok, e)
