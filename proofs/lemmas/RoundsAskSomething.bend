# that a round of the lock's questions `ez add` and `ez remove` ask holds one
import Base
import ../../src/lock/plan.bend as P
import ../../src/lock/world.bend as W
import ../../src/relock/relock.bend as R
import ../../src/add/plan.bend as AP
import ../../src/add/relock.bend as AR
import ../../src/remove/relock.bend as RR
import ../../src/ws/relock.bend as Rel

# whether what `ez add` does next is a round with no question for the lock
def add.idle(nx: AR.Next) -> Bool:
  match nx:
    case AR.AskGit{_asks}:
      False{}
    case AR.AskHub{_asks}:
      False{}
    case AR.AskLock{asks}:
      List.is_empty(&2, W.Ask, asks)
    case AR.Planned{_pl}:
      False{}

# whether what `ez remove` does next is
def remove.idle(nx: RR.Next) -> Bool:
  match nx:
    case RR.AskLock{asks}:
      List.is_empty(&2, W.Ask, asks)
    case RR.Planned{_pl}:
      False{}

# LAW: a round made of the lock's questions is not
law add_asks:
  for asks: List<&2, W.Ask>
  for pl: Unit -> P.Plan
  {add.idle(AR.next.asks(asks, pl)) == False{} : Bool}

def add_asks(asks, _pl):
  match asks:
    case []:
      {==}
    case _hd <> _tl:
      {==}

# LAW: so of `ez remove`'s
law remove_asks:
  for asks: List<&2, W.Ask>
  for pl: Unit -> P.Plan
  {remove.idle(RR.next.asks(asks, pl)) == False{} : Bool}

def remove_asks(asks, _pl):
  match asks:
    case []:
      {==}
    case _hd <> _tl:
      {==}

# LAW: so once the add is planned
law add_made:
  for refused: Bool
  for +w: AR.World
  {add.idle(AR.next.made(refused, w)) == False{} : Bool}

def add_made(refused, w):
  match refused:
    case True{}:
      {==}
    case False{}:
      add_asks(R.asks(P.step(AR.lock.world(w))), _u => AR.plan(w))

# LAW: so whatever the add does next
law add_next:
  for nx: AP.Next
  for +w: AR.World
  {add.idle(AR.next.add(nx, w)) == False{} : Bool}

def add_next(nx, w):
  match nx:
    case AP.AskGit{_asks}:
      {==}
    case AP.AskHub{_asks}:
      {==}
    case AP.Planned{pl}:
      add_made(R.refuses(pl), w)

# LAW: so once a workspace's add is planned
law add_ws_made:
  for refused: Bool
  for +root: Rel.Rooted
  for +w: AR.World
  {add.idle(Rel.add.next.made(refused, root, w)) == False{} : Bool}

def add_ws_made(refused, root, w):
  match refused:
    case True{}:
      {==}
    case False{}:
      add_asks(R.asks(Rel.lock.step(Rel.add.lock(root, w))), _u => Rel.add.plan(root, w))

# LAW: so whatever a workspace's add does next
law add_ws_next:
  for nx: AP.Next
  for +root: Rel.Rooted
  for +w: AR.World
  {add.idle(Rel.add.next.add(nx, root, w)) == False{} : Bool}

def add_ws_next(nx, root, w):
  match nx:
    case AP.AskGit{_asks}:
      {==}
    case AP.AskHub{_asks}:
      {==}
    case AP.Planned{pl}:
      add_ws_made(R.refuses(pl), root, w)

# LAW: so once the remove is planned
law remove_made:
  for refused: Bool
  for +w: RR.World
  {remove.idle(RR.next.made(refused, w)) == False{} : Bool}

def remove_made(refused, w):
  match refused:
    case True{}:
      {==}
    case False{}:
      remove_asks(R.asks(P.step(RR.lock.world(w))), _u => RR.plan(w))

# LAW: so once a workspace's remove is planned
law remove_ws_made:
  for refused: Bool
  for +root: Rel.Rooted
  for +w: RR.World
  {remove.idle(Rel.remove.next.made(refused, root, w)) == False{} : Bool}

def remove_ws_made(refused, root, w):
  match refused:
    case True{}:
      {==}
    case False{}:
      remove_asks(R.asks(Rel.lock.step(Rel.remove.lock(root, w))), _u => Rel.remove.plan(root, w))
