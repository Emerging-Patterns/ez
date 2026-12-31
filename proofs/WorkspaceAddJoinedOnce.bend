# proofs of laws/WorkspaceAddJoinedOnce.bend
import Base
import ../src/check/eq.bend as Eq
import ../src/check/str.bend as Str
import ../src/pkg/pkg.bend as K
import ../src/ws/workspace.bend as WS
import ../src/lock/world.bend as W
import ../src/lock/book.bend as Book
import ../src/ledger/upgrade.bend as Upg
import ../src/add/moves.bend as Mvs
import ../src/ws/joint.bend as J
import ../src/ws/moved.bend as Mv
import ../src/ws/relock.bend as Rel
import ../src/ws/spread.bend as Sp
import ../laws/WorkspaceAddJoinedOnce.bend as Laws
import ./WorkspaceUpgradeKeptOnce.bend as Kept

# a round ends the rounds or goes on with them, in `cascade.go` and here
law turn_moves:
  for same: Bool
  for +ms: List<&2, Mv.Shift>
  for goon: Unit -> Mv.Cascaded
  for go: Unit -> List<&2, Mv.Shift>
  for +files: List<&2, K.Source>
  for +jj: J.Joint
  for e: {Mv.cascaded.moves(goon(Unit{})) == go(Unit{}) : List<&2, Mv.Shift>}
  {Mv.cascaded.moves(Mv.cascade.turn(same, ms, goon, files, jj)) == Mv.cascade.pick(same, ms, go)
    : List<&2, Mv.Shift>}

def turn_moves(same, _ms, _goon, _go, _files, _jj, e):
  match same:
    case True{}:
      {==}
    case False{}:
      e

law rounds_moves:
  for fuel: Nat
  for +ms: List<&2, Mv.Shift>
  for +book: Book.Book
  for +fs: List<&2, J.Found>
  for +files: List<&2, K.Source>
  for +old: List<&2, Mv.Held>
  for +base: List<&2, Mv.Held>
  {Mv.cascaded.moves(Mv.cascade.rounds(fuel, ms, book, fs, files, old, base))
    == Mv.cascade.go(fuel, Mv.Ctx{book, fs, files, old, base, ""}, ms) : List<&2, Mv.Shift>}

def rounds_moves(fuel, ms, book, fs, files, old, base):
  match fuel:
    case 0n:
      {==}
    case 1n++f:
      +after = Mv.rewrite(Mv.swaps(ms), files)
      +next = Mv.moves(old, Mv.now(J.joint(book, fs, after)), base, "")
      turn_moves(Mv.moves.eq(ms, next), ms, _u => Mv.cascade.rounds(f, next, book, fs, files, old, base),
        _u => Mv.cascade.go(f, Mv.Ctx{book, fs, files, old, base, ""}, next), after, J.joint(book, fs, after),
        rounds_moves(f, next, book, fs, files, old, base))

law first_moves:
  for first: List<&2, Mv.Shift>
  for +book: Book.Book
  for +fs: List<&2, J.Found>
  for +files: List<&2, K.Source>
  for +old: List<&2, Mv.Held>
  for +base: List<&2, Mv.Held>
  for +e: {Mv.moves(old, Mv.now(J.joint(book, fs, files)), base, "") == first : List<&2, Mv.Shift>}
  for +jj: J.Joint
  {Mv.cascaded.moves(Mv.cascade.first(first, book, fs, files, old, base, jj))
    == Mv.cascade.go((List.length(&2, Mv.Held, old) + 1n : Nat), Mv.Ctx{book, fs, files, old, base, ""}, first)
    : List<&2, Mv.Shift>}

def first_moves(first, book, fs, files, old, base, e, jj):
  match first:
    case []:
      Equal.sym(List<&2, Mv.Shift>,
        Mv.cascade.go((List.length(&2, Mv.Held, old) + 1n : Nat), Mv.Ctx{book, fs, files, old, base, ""}, []), [],
        Kept.cascade_still((List.length(&2, Mv.Held, old) + 1n : Nat), book, fs, files, old, base, "", e))
    case h <> t:
      rounds_moves((List.length(&2, Mv.Held, old) + 1n : Nat), h <> t, book, fs, files, old, base)

def Laws.kept_moves(book, fs, files, lock):
  first_moves(Mv.moves(Mv.locked(lock), Mv.now(J.joint(book, fs, files)), Mv.now(J.joint(book, fs, files)), ""),
    book, fs, files, Mv.locked(lock), Mv.now(J.joint(book, fs, files)), {==}, J.joint(book, fs, files))

law turn_joint:
  for same: Bool
  for +ms: List<&2, Mv.Shift>
  for goon: Unit -> Mv.Cascaded
  for +book: Book.Book
  for +fs: List<&2, J.Found>
  for +files: List<&2, K.Source>
  for e: {Laws.again(Mv.cascaded.joined(goon(Unit{})), book, fs) == Mv.cascaded.joined(goon(Unit{})) : Mv.Joined}
  {Laws.again(Mv.cascaded.joined(Mv.cascade.turn(same, ms, goon, files, J.joint(book, fs, files))), book, fs)
    == Mv.cascaded.joined(Mv.cascade.turn(same, ms, goon, files, J.joint(book, fs, files))) : Mv.Joined}

def turn_joint(same, _ms, _goon, _book, _fs, _files, e):
  match same:
    case True{}:
      {==}
    case False{}:
      e

law rounds_joint:
  for fuel: Nat
  for +ms: List<&2, Mv.Shift>
  for +book: Book.Book
  for +fs: List<&2, J.Found>
  for +files: List<&2, K.Source>
  for +old: List<&2, Mv.Held>
  for +base: List<&2, Mv.Held>
  {Laws.again(Mv.cascaded.joined(Mv.cascade.rounds(fuel, ms, book, fs, files, old, base)), book, fs)
    == Mv.cascaded.joined(Mv.cascade.rounds(fuel, ms, book, fs, files, old, base)) : Mv.Joined}

def rounds_joint(fuel, ms, book, fs, files, old, base):
  match fuel:
    case 0n:
      {==}
    case 1n++f:
      +after = Mv.rewrite(Mv.swaps(ms), files)
      +next = Mv.moves(old, Mv.now(J.joint(book, fs, after)), base, "")
      turn_joint(Mv.moves.eq(ms, next), ms, _u => Mv.cascade.rounds(f, next, book, fs, files, old, base),
        book, fs, after, rounds_joint(f, next, book, fs, files, old, base))

law first_joint:
  for first: List<&2, Mv.Shift>
  for +book: Book.Book
  for +fs: List<&2, J.Found>
  for +files: List<&2, K.Source>
  for +old: List<&2, Mv.Held>
  for +base: List<&2, Mv.Held>
  {Laws.again(Mv.cascaded.joined(Mv.cascade.first(first, book, fs, files, old, base, J.joint(book, fs, files))),
      book, fs)
    == Mv.cascaded.joined(Mv.cascade.first(first, book, fs, files, old, base, J.joint(book, fs, files)))
    : Mv.Joined}

def first_joint(first, book, fs, files, old, base):
  match first:
    case []:
      {==}
    case h <> t:
      rounds_joint((List.length(&2, Mv.Held, old) + 1n : Nat), h <> t, book, fs, files, old, base)

def Laws.kept_is_joint(book, fs, files, lock):
  first_joint(Mv.moves(Mv.locked(lock), Mv.now(J.joint(book, fs, files)), Mv.now(J.joint(book, fs, files)), ""),
    book, fs, files, Mv.locked(lock), Mv.now(J.joint(book, fs, files)))

# two listings found one are one
law same_files:
  for aa: List<&2, K.Source>
  for bb: List<&2, K.Source>
  for +e: {Rel.files.same(aa, bb) == True{} : Bool}
  {aa == bb : List<&2, K.Source>}

def same_files(aa, bb, e):
  match aa bb:
    case Nil{} Nil{}:
      {==}
    case Nil{} Con{+h, +t}:
      Eq.bit.absurd(&2, {[] == h <> t : List<&2, K.Source>}, e)
    case Con{+h, +t} Nil{}:
      Eq.bit.absurd(&2, {h <> t == [] : List<&2, K.Source>}, e)
    case Con{K.Source{+aat, +atext}, +ar} Con{K.Source{+bat, +btext}, +br}:
      +here = Bool.and(String.eq(aat, bat), String.eq(atext, btext))
      +pair : {here == True{} : Bool} = Eq.and.left(here, Rel.files.same(ar, br), e)
      %Str.string_eq_true(aat, bat, Eq.and.left(String.eq(aat, bat), String.eq(atext, btext), pair))
        : {K.Source{aat, atext} <> ar == K.Source{_, btext} <> br : List<&2, K.Source>}
      %Str.string_eq_true(atext, btext, Eq.and.right(String.eq(aat, bat), String.eq(atext, btext), pair))
        : {K.Source{aat, atext} <> ar == K.Source{aat, _} <> br : List<&2, K.Source>}
      %same_files(ar, br, Eq.and.right(here, Rel.files.same(ar, br), e))
        : {K.Source{aat, atext} <> ar == K.Source{aat, atext} <> _ : List<&2, K.Source>}
      {==}

# the lock's own reading, given the joint ledger it would make
law read_joined:
  for rd: WS.Read
  for +at: String
  for +book: Book.Book
  for +fs: List<&2, J.Found>
  for +listing: W.Listing
  for +lock: String
  for +rs: List<&2, W.Reply>
  {Rel.lock.read.joined(rd, J.joint(book, fs, J.files(listing)), at, book, fs, listing, lock, rs)
    == Rel.lock.read(rd, at, book, fs, listing, lock, rs) : Rel.Lock}

def read_joined(rd, at, book, fs, listing, lock, rs):
  match rd:
    case WS.Lone{}:
      {==}
    case WS.Bad{_why}:
      {==}
    case WS.Root{_spec}:
      {==}

law lock_same:
  for same: Bool
  for +files: List<&2, K.Source>
  for +book: Book.Book
  for +fs: List<&2, J.Found>
  for root: Rel.Rooted
  for +rs: List<&2, W.Reply>
  for +e: {Rel.files.same(files, J.files(Rel.rooted.listing(root))) == same : Bool}
  {Rel.lock.same(same, J.joint(book, fs, files), Rel.Ledgers{book, fs}, root, rs)
    == Rel.lock.of(Rel.Ledgers{book, fs}, root, rs) : Rel.Lock}

def lock_same(same, files, book, fs, root, rs, e):
  match same:
    case False{}:
      {==}
    case True{}:
      match root:
        case Rel.Rooted{+at, _rel, _book, _found, +listing, +lock}:
          %Equal.sym(List<&2, K.Source>, files, J.files(listing), same_files(files, J.files(listing), e))
            : {Rel.lock.read.joined(WS.spec.of(Book.text(book)), J.joint(book, fs, _), at, book, fs, listing, lock, rs)
              == Rel.lock.read(WS.spec.of(Book.text(book)), at, book, fs, listing, lock, rs) : Rel.Lock}
          read_joined(WS.spec.of(Book.text(book)), at, book, fs, listing, lock, rs)

def Laws.lock_given(kp, book, fs, root, rs):
  match kp:
    case Mv.Unjoined{}:
      {==}
    case Mv.Joined{+files, _jj}:
      lock_same(Rel.files.same(files, J.files(Rel.rooted.listing(root))), files, book, fs, root, rs, {==})

# one move or more, with the files they leave
law on_moves:
  for ss: List<&2, Upg.Swap>
  for +lg: Rel.Ledgers
  for +listing: W.Listing
  for +lock: String
  {Rel.turned.swaps(Rel.turned.on(ss, lg, listing, lock)) == Rel.swaps.on(ss, lg, listing, lock)
    : List<&2, Upg.Swap>}

def on_moves(ss, lg, listing, lock):
  match ss:
    case []:
      {==}
    case +hd <> +tl:
      match lg:
        case Rel.Ledgers{+book, +fs}:
          +files = J.files(Mvs.listing(hd <> tl, listing))
          Equal.cong(List<&2, Mv.Shift>, List<&2, Upg.Swap>,
            ms => List.append(&2, Upg.Swap, hd <> tl, Mv.swaps(ms)),
            Mv.cascaded.moves(Mv.cascade.kept(book, fs, files, lock)),
            Mv.cascade(Mv.ctx(book, fs, files, lock, "")),
            Laws.kept_moves(book, fs, files, lock))

def Laws.turned_moves(root, own, ch, lg):
  on_moves(Mvs.join(own, Rel.swaps.of(Rel.rooted.ledgers(root), ch)), lg, Rel.rooted.listing(root),
    Rel.rooted.lock(root))

law on_locks:
  for ss: List<&2, Upg.Swap>
  for +lg: Rel.Ledgers
  for +listing: W.Listing
  for +lock: String
  for +after: Rel.Rooted
  for +rs: List<&2, W.Reply>
  {Rel.lock.kept(Rel.turned.joined(Rel.turned.on(ss, lg, listing, lock)), lg, after, rs)
    == Rel.lock.of(lg, after, rs) : Rel.Lock}

def on_locks(ss, lg, listing, lock, after, rs):
  match ss:
    case []:
      {==}
    case +hd <> +tl:
      match lg:
        case Rel.Ledgers{+book, +fs}:
          +files = J.files(Mvs.listing(hd <> tl, listing))
          +kp = Mv.cascaded.joined(Mv.cascade.kept(book, fs, files, lock))
          %Laws.kept_is_joint(book, fs, files, lock)
            : {Rel.lock.kept(_, Rel.Ledgers{book, fs}, after, rs) == Rel.lock.of(Rel.Ledgers{book, fs}, after, rs)
              : Rel.Lock}
          Laws.lock_given(kp, book, fs, after, rs)

def Laws.turned_locks(root, own, ch, lg, after, rs):
  on_locks(Mvs.join(own, Rel.swaps.of(Rel.rooted.ledgers(root), ch)), lg, Rel.rooted.listing(root),
    Rel.rooted.lock(root), after, rs)
