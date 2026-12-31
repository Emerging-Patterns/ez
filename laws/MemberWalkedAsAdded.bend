# A workspace member has one name. Its package is walked over every file git
# lists that `ez add` finds in a checkout and `ez publish` finds on disk: the
# `.bend` files, the LICENSE beside a file, the README.md beside the entry,
# and the foreign bodies. So a program that adds a member from outside, a
# package that imports it, and the workspace's own lock name the same package
# by the same hash.
#
# Trusted, not proved: that `git ls-files` lists the files `K.along.paths`
# names (src/pkg/pkg.bend), and that these are all a walk takes besides
# `.bend` files, as bend publishes them.
#
# also rests on: laws/LicenseGoesAlong.bend, laws/ReadmeGoesAlong.bend,
# laws/ForeignLicenseGoesAlong.bend
import Base
import ../src/pkg/pkg.bend as K
import ../src/lock/lock.bend as L
import ../src/lock/world.bend as W
import ../src/lock/book.bend as Book
import ../src/lock/up.bend as Up
import ../src/doctor/plan.bend as DP
import ../src/ws/workspace.bend as WWorkspace
import ../src/ws/joint.bend as J
import ../src/ws/moved.bend as Mv
import ../src/ws/doctor.bend as Doc

# a file of a checkout, kept among the `.bend` files when it is one
def bends.put(hit: Bool, src: K.Source, rest: List<&2, K.Source>) -> List<&2, K.Source>:
  match hit:
    case True{}:
      src <> rest
    case False{}:
      rest

# the `.bend` files of a checkout, which ez lists as its sources
def bends(cs: List<&2, K.Source>) -> List<&2, K.Source>:
  match cs:
    case []:
      []
    case K.Source{+at, text} <> tl:
      bends.put(String.ends_with(at, ".bend"), K.Source{at, text}, bends(tl))

# a file of a checkout, kept among the others when it is no `.bend` file
def others.put(hit: Bool, found: J.Found, rest: List<&2, J.Found>) -> List<&2, J.Found>:
  match hit:
    case True{}:
      rest
    case False{}:
      found <> rest

# every other file, which ez lists with the ledgers
def others(cs: List<&2, K.Source>, +pn: L.Pins) -> List<&2, J.Found>:
  match cs:
    case []:
      []
    case K.Source{+at, text} <> tl:
      others.put(String.ends_with(at, ".bend"), J.found(at, text, pn), others(tl, pn))

# LAW: a member's package walked over what ez lists of a workspace is the one
# walked over the whole checkout, which is the walk `ez add` makes, from any
# entry and with any fuel
law member_walked_as_added:
  for +fuel: Nat
  for +entry: String
  for +cs: List<&2, K.Source>
  for +pn: L.Pins
  {K.of.fuel(fuel, entry, J.tree(others(cs, pn), bends(cs))) == K.of.fuel(fuel, entry, cs) : K.Walked}

# LAW: the joint ledger a workspace is locked from takes every member's hash
# from that walk
law joint_walks_listed:
  for +book: Book.Book
  for +spec: WWorkspace.Spec
  for +fs: List<&2, J.Found>
  for +files: List<&2, K.Source>
  for es: {WWorkspace.spec.of(Book.text(book)) == WWorkspace.Root{spec} : WWorkspace.Read}
  {J.joint(book, fs, files)
    == J.joint.members(WWorkspace.members(spec, WWorkspace.root.of(Book.text(book)), J.ledgers(fs)), book, fs,
      J.tree(fs, files)) : J.Joint}

# LAW: an upgrade answers for every member from that walk, over the files with
# every line it rewrites rewritten, `walked`, and hands the lock planner the
# files it is still to rewrite, `listed`
law moved_walks_listed:
  for +jj: J.Joint
  for +fs: List<&2, J.Found>
  for +listed: List<&2, K.Source>
  for +walked: List<&2, K.Source>
  for +args: W.Args
  for +ledger: Maybe<&2, Book.Book>
  for listing: W.Listing
  for +replies: List<&2, W.Reply>
  for +ups: List<&2, Up.Reply>
  {Mv.world.moved(jj, fs, listed, walked, W.World{args, ledger, listing, replies, ups})
    == W.World{args, J.joint.book(jj, ledger), W.Listed{Mv.sources(listed)},
      List.append(&2, W.Reply, replies, J.seeds(jj, J.tree(fs, walked))), ups} : W.World}

# LAW: and `ez doctor` judges every member by it
law doctor_walks_listed:
  for +book: Book.Book
  for +found: List<&2, J.Found>
  for +fs: List<&2, W.Source>
  for +lock: String
  {Doc.listing.notes(W.Listed{fs}, book, found, lock)
    == Doc.resolved.notes(J.resolved(book, found, J.files.of(fs)), fs, J.tree(found, J.files.of(fs)),
      Mv.locked(lock)) : List<&2, DP.Note>}
