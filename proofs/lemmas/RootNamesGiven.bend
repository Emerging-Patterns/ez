# and so is a workspace root's step (laws/LockChecksTreesOnce.bend)
import Base
import ../../src/lock/world.bend as W
import ../../src/lock/up.bend as Up
import ../../src/lock/plan.bend as P
import ../../src/lock/book.bend as Book
import ../../src/ws/up.bend as U
import ../../src/ws/workspace.bend as WS
import ../../src/ws/joint.bend as J
import ../../laws/LockReadsNamesOnce.bend as Once
import ../LockReadsNamesOnce.bend as POnce
import ./NamesGiven.bend as N

# a workspace root's plain lock plans on the World as it is, so the step from
# its listing's names is its step
law root_plain:
  for fine: Bool
  for +why: String
  for +fr: P.Fronts
  for +args: W.Args
  for +ledger: Maybe<&2, Book.Book>
  for +listing: W.Listing
  for +replies: List<&2, W.Reply>
  for +ups: List<&2, Up.Reply>
  for +e: {fr == P.fronts(listing) : P.Fronts}
  {U.step.plain.fronted(fine, why, fr, W.World{args, ledger, listing, replies, ups})
    == U.step.plain(fine, why, W.World{args, ledger, listing, replies, ups}) : P.Step}

def root_plain(fine, why, fr, args, ledger, listing, replies, ups, e):
  match fine:
    case True{}:
      %Equal.sym(P.Fronts, fr, P.fronts(listing), e)
        : {P.step.fronted(_, W.World{args, ledger, listing, replies, ups})
          == P.step(W.World{args, ledger, listing, replies, ups}) : P.Step}
      Once.step_given(args, ledger, listing, replies, ups)
    case False{}:
      {==}

law root_at:
  for up: Bool
  for +fr: P.Fronts
  for +book: Book.Book
  for +spec: WS.Spec
  for +fs: List<&2, J.Found>
  for +lock: String
  for +args: W.Args
  for +ledger: Maybe<&2, Book.Book>
  for +listing: W.Listing
  for +replies: List<&2, W.Reply>
  for +ups: List<&2, Up.Reply>
  for +e: {fr == P.fronts(listing) : P.Fronts}
  for +same: {W.args.upgrade(W.World{args, ledger, listing, replies, ups}) == up : Bool}
  {U.step.at(up, fr, U.Back{book, spec, fs, lock}, W.World{args, ledger, listing, replies, ups})
    == U.step(U.Back{book, spec, fs, lock}, W.World{args, ledger, listing, replies, ups}) : P.Step}

def root_at(up, fr, book, spec, fs, lock, args, ledger, listing, replies, ups, e, same):
  match up:
    case True{}:
      {==}
    case False{}:
      %Equal.sym(Bool, W.args.upgrade(W.World{args, ledger, listing, replies, ups}), False{}, same)
        : {U.step.at(False{}, fr, U.Back{book, spec, fs, lock}, W.World{args, ledger, listing, replies, ups})
          == U.step.plain(String.is_empty(U.stale(U.Back{book, spec, fs, lock}, W.World{args, ledger, listing,
            replies, ups})),
            U.stale(U.Back{book, spec, fs, lock}, W.World{args, ledger, listing, replies, ups}),
            U.world.at(_, book, fs, lock, W.World{args, ledger, listing, replies, ups})) : P.Step}
      root_plain(String.is_empty(U.stale(U.Back{book, spec, fs, lock}, W.World{args, ledger, listing, replies, ups})),
        U.stale(U.Back{book, spec, fs, lock}, W.World{args, ledger, listing, replies, ups}), fr, args, ledger,
          listing, replies, ups, e)

# and from the names a World of answers holds
law root_named:
  for names: Maybe<&2, P.Fronts>
  for +book: Book.Book
  for +spec: WS.Spec
  for +fs: List<&2, J.Found>
  for +lock: String
  for +args: W.Args
  for +ledger: Maybe<&2, Book.Book>
  for +listing: W.Listing
  for +replies: List<&2, W.Reply>
  for +ups: List<&2, Up.Reply>
  for +e: {P.fronts.or(names, listing) == P.fronts(listing) : P.Fronts}
  {U.step.named(names, U.Back{book, spec, fs, lock}, W.World{args, ledger, listing, replies, ups})
    == U.step(U.Back{book, spec, fs, lock}, W.World{args, ledger, listing, replies, ups}) : P.Step}

def root_named(names, book, spec, fs, lock, args, ledger, listing, replies, ups, e):
  match names:
    case None{}:
      {==}
    case Some{+fr}:
      root_at(W.args.upgrade(W.World{args, ledger, listing, replies, ups}), fr, book, spec, fs, lock, args, ledger,
        listing, replies, ups,
        e, {==})
