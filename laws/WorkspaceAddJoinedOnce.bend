# `ez add` at a workspace root joins the members with the root once for each
# state they can be in. The rounds that find which members an add moves by
# their hash end on the joint ledger of the files the moves leave, which is
# the one the root's lock is then made over, so it is handed on and not made
# again. A joint ledger is handed on with the files it was made of, and the
# lock takes it only when those are the files it would join. The lock and the
# moves are what they were when each made its own.
#
# Internal, not interface: this ties what the interpreter runs (ws/rounds.bend)
# to the `add.swaps` and `add.lock` the command's other laws are stated over.
import Base
import ../src/pkg/pkg.bend as K
import ../src/lock/world.bend as W
import ../src/lock/book.bend as Book
import ../src/ledger/upgrade.bend as Upg
import ../src/ws/joint.bend as J
import ../src/ws/moved.bend as Mv
import ../src/ws/relock.bend as Rel
import ../src/ws/spread.bend as Sp

# a kept joint ledger made again from the files kept with it. Law vocabulary.
def again(kp: Mv.Joined, +book: Book.Book, +fs: List<&2, J.Found>) -> Mv.Joined:
  match kp:
    case Mv.Unjoined{}:
      Mv.Unjoined{}
    case Mv.Joined{+files, _jj}:
      Mv.Joined{files, J.joint(book, fs, files)}

# LAW: the members moved are the ones the rounds move
law kept_moves:
  for +book: Book.Book
  for +fs: List<&2, J.Found>
  for +files: List<&2, K.Source>
  for +lock: String
  {Mv.cascaded.moves(Mv.cascade.kept(book, fs, files, lock))
    == Mv.cascade(Mv.ctx(book, fs, files, lock, "")) : List<&2, Mv.Shift>}

# LAW: and what is kept is the joint ledger of the files kept with it
law kept_is_joint:
  for +book: Book.Book
  for +fs: List<&2, J.Found>
  for +files: List<&2, K.Source>
  for +lock: String
  {again(Mv.cascaded.joined(Mv.cascade.kept(book, fs, files, lock)), book, fs)
    == Mv.cascaded.joined(Mv.cascade.kept(book, fs, files, lock)) : Mv.Joined}

# LAW: a lock given such a ledger is the lock that makes its own
law lock_given:
  for kp: Mv.Joined
  for +book: Book.Book
  for +fs: List<&2, J.Found>
  for +root: Rel.Rooted
  for +rs: List<&2, W.Reply>
  {Rel.lock.kept(again(kp, book, fs), Rel.Ledgers{book, fs}, root, rs)
    == Rel.lock.of(Rel.Ledgers{book, fs}, root, rs) : Rel.Lock}

# LAW: an add moves the import lines it moved
law turned_moves:
  for +root: Rel.Rooted
  for +own: List<&2, Upg.Swap>
  for +ch: Sp.Change
  for +lg: Rel.Ledgers
  {Rel.turned.swaps(Rel.add.turned(root, own, ch, lg)) == Rel.add.swaps.of(root, own, ch, lg)
    : List<&2, Upg.Swap>}

# LAW: and the lock given what that kept is the lock of the files it leaves
law turned_locks:
  for +root: Rel.Rooted
  for +own: List<&2, Upg.Swap>
  for +ch: Sp.Change
  for +lg: Rel.Ledgers
  for +after: Rel.Rooted
  for +rs: List<&2, W.Reply>
  {Rel.lock.kept(Rel.turned.joined(Rel.add.turned(root, own, ch, lg)), lg, after, rs)
    == Rel.lock.of(lg, after, rs) : Rel.Lock}
