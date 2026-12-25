# A workspace has one lock, at its root, and every member's ez.toml is read
# with the pins it holds. The lock is made from the joint ledger, which holds
# a member's repo as the root reads it (`J.source.at`), so what a member asks
# for is compared from the root too: its repo as the member's directory reads
# it, against the repo the lock records. So the pin locked for a member's
# dependency answers the member's ask, however the member writes the path to
# the repo, `../dep` and `../../libs/dep` alike.
#
# A member's ez.toml is in the directory it is listed in, and it is read the
# same by a command run at the root and by one run in the member.
#
# also rests on: laws/AskReadsWithItsPin.bend for what a pin that answers an
# ask fills, laws/NormIsIdempotent.bend for paths compared after they are
# normalised, and laws/LockRecordsItsPins.bend for what the lock records.
import Base
import ../src/ledger/manifest.bend as M
import ../src/lock/book.bend as Book
import ../src/ws/workspace.bend as WWorkspace
import ../src/ws/joint.bend as J
import ../src/ws/root.bend as WRoot
import ../src/ws/hop.bend as WHop

# LAW: a member's git ask is answered by the pin the joint ledger holds for
# it, as long as whatever else the ask gives agrees with the pin
law member_answered:
  for +dir: String
  for +url: String
  for +tag: String
  for +rev: String
  for +root: String
  for +nar: String
  for +vend: Bool
  for +prev: String
  for +proot: String
  for +pnar: String
  for +pvend: Bool
  for named: {String.is_empty(url) == False{} : Bool}
  for sr: {Book.same.if(rev, prev) == True{} : Bool}
  for st: {Book.same.root(root, proot) == True{} : Bool}
  for sn: {Book.same.if(nar, pnar) == True{} : Bool}
  {Book.source.answers(dir, M.Git{url, rev, tag, root, nar, vend},
      J.source.at(dir, M.Git{url, prev, tag, proot, pnar, pvend}))
    == True{} : Bool}

# LAW: and its hub ask by the pin of the same name
law member_hub_answered:
  for +dir: String
  for +nv: String
  for named: {String.is_empty(nv) == False{} : Bool}
  {Book.source.answers(dir, M.Hub{nv}, J.source.at(dir, M.Hub{nv})) == True{} : Bool}

# LAW: an ez.toml listed under the root is read in its own directory, with
# the root's lock
law listed_with_root_lock:
  for +path: String
  for +text: String
  for +toml: String
  for +lock: String
  for +ledger: WWorkspace.Ledger
  for own: {WWorkspace.ledger.of(path, text) == Some{ledger} : Maybe<&2, WWorkspace.Ledger>}
  {J.found(path, text, Book.held(Book.book(toml, "", lock)))
    == J.Found{path, Book.book(text, WWorkspace.segs.text(WWorkspace.ledger.dir(ledger)), lock)} : J.Found}

# LAW: and a command run in that directory reads it the same
law member_reads_the_same:
  for +text: String
  for +lock: String
  for +root: List<&2, String>
  for +dir: List<&2, String>
  {Book.of.files(Some{text}, WHop.lock.under(WRoot.Within{root, dir}), Some{lock})
    == Some{Book.book(text, WWorkspace.segs.text(dir), lock)} : Maybe<&2, Book.Book>}
