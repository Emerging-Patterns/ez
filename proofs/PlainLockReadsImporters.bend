# proofs of laws/PlainLockReadsImporters.bend
import Base
import ../src/check/eq.bend as Eq
import ../src/lock/world.bend as W
import ../src/lock/book.bend as Book
import ../src/lock/up.bend as Up
import ../src/lock/lock.bend as L
import ../src/lock/plan.bend as P
import ../src/pkg/pkg.bend as K
import ../src/ws/up.bend as U
import ../laws/PlainLockReadsImporters.bend as Laws
import ./lemmas/SameImports.bend as M2

# what a source left out gives the walk

# LAW: imports that name no package name none by hash
law none_hashed:
  for hs: List<&2, String>
  for ns: Bool
  for e: {Bool.and(List.is_empty(&2, String, hs), ns) == True{} : Bool}
  {hs == [] : List<&2, String>}

def none_hashed(hs, _ns, e):
  match hs:
    case []:
      {==}
    case h <> t:
      Eq.bit.absurd(&2, {h <> t == [] : List<&2, String>}, e)

# LAW: and none by name
law none_named:
  for hs: Bool
  for ns: List<&2, String>
  for e: {Bool.and(hs, List.is_empty(&2, String, ns)) == True{} : Bool}
  {ns == [] : List<&2, String>}

def none_named(hs, ns, e):
  match hs:
    case False{}:
      Eq.bit.absurd(&2, {ns == [] : List<&2, String>}, e)
    case True{}:
      match ns:
        case []:
          {==}
        case h <> t:
          Eq.bit.absurd(&2, {h <> t == [] : List<&2, String>}, e)

# LAW: a source under `.ez/`, or with no package named by hash, gives no root
law no_root:
  for ez: Bool
  for hs: List<&2, String>
  for ns: Bool
  for e: {Bool.or(ez, Bool.and(List.is_empty(&2, String, hs), ns)) == True{} : Bool}
  {Bool.pick(List<&2, String>, ez, [], hs) == [] : List<&2, String>}

def no_root(ez, hs, ns, e):
  match ez:
    case True{}:
      {==}
    case False{}:
      none_hashed(hs, ns, e)

# LAW: and one with no package named gives no name
law no_name:
  for ez: Bool
  for hs: Bool
  for ns: List<&2, String>
  for e: {Bool.or(ez, Bool.and(hs, List.is_empty(&2, String, ns))) == True{} : Bool}
  {Bool.pick(List<&2, String>, ez, [], ns) == [] : List<&2, String>}

def no_name(ez, hs, ns, e):
  match ez:
    case True{}:
      {==}
    case False{}:
      none_named(hs, ns, e)

# LAW: a source left out gave no root
law rootless_root:
  for src: W.Source
  for e: {P.rootless(src) == True{} : Bool}
  {P.roots.one(src) == [] : List<&2, String>}

def rootless_root(src, e):
  match src:
    case W.Source{+at, +text}:
      no_root(String.starts_with(at, ".ez/"), L.specs(K.header(text)),
        List.is_empty(&2, String, L.named(K.header(text))), e)

# LAW: and no name
law rootless_name:
  for src: W.Source
  for e: {P.rootless(src) == True{} : Bool}
  {P.roots.named.one(src) == [] : List<&2, String>}

def rootless_name(src, e):
  match src:
    case W.Source{+at, +text}:
      no_name(String.starts_with(at, ".ez/"),
        List.is_empty(&2, String, L.specs(K.header(text))), L.named(K.header(text)), e)

# LAW: one source left out or kept leaves the roots as they were
law put_roots:
  for gone: Bool
  for +src: W.Source
  for +kept: List<&2, W.Source>
  for +rest: List<&2, W.Source>
  for e: {P.rootless(src) == gone : Bool}
  for er: {P.roots(kept) == P.roots(rest) : List<&2, String>}
  {P.roots(P.sift.put(gone, src, kept))
    == List.append(&2, String, P.roots.one(src), P.roots(rest)) : List<&2, String>}

def put_roots(gone, src, kept, rest, e, er):
  match gone:
    case True{}:
      %Equal.sym(List<&2, String>, P.roots.one(src), [], rootless_root(src, e))
        : {P.roots(kept) == List.append(&2, String, _, P.roots(rest)) : List<&2, String>}
      er
    case False{}:
      Equal.cong(List<&2, String>, List<&2, String>,
        rs => List.append(&2, String, P.roots.one(src), rs), P.roots(kept), P.roots(rest), er)

# LAW: and the names
law put_named:
  for gone: Bool
  for +src: W.Source
  for +kept: List<&2, W.Source>
  for +rest: List<&2, W.Source>
  for e: {P.rootless(src) == gone : Bool}
  for er: {P.roots.named(kept) == P.roots.named(rest) : List<&2, String>}
  {P.roots.named(P.sift.put(gone, src, kept))
    == List.append(&2, String, P.roots.named.one(src), P.roots.named(rest)) : List<&2, String>}

def put_named(gone, src, kept, rest, e, er):
  match gone:
    case True{}:
      %Equal.sym(List<&2, String>, P.roots.named.one(src), [], rootless_name(src, e))
        : {P.roots.named(kept) == List.append(&2, String, _, P.roots.named(rest))
          : List<&2, String>}
      er
    case False{}:
      Equal.cong(List<&2, String>, List<&2, String>,
        rs => List.append(&2, String, P.roots.named.one(src), rs), P.roots.named(kept),
        P.roots.named(rest), er)

# LAW: the sources that import a package give every root
law sift_roots:
  for fs: List<&2, W.Source>
  {P.roots(P.sift(fs)) == P.roots(fs) : List<&2, String>}

def sift_roots(fs):
  match fs:
    case []:
      {==}
    case +h <> +t:
      put_roots(P.rootless(h), h, P.sift(t), t, {==}, sift_roots(t))

# LAW: and every name
law sift_named:
  for fs: List<&2, W.Source>
  {P.roots.named(P.sift(fs)) == P.roots.named(fs) : List<&2, String>}

def sift_named(fs):
  match fs:
    case []:
      {==}
    case +h <> +t:
      put_named(P.rootless(h), h, P.sift(t), t, {==}, sift_named(t))

# a plain lock over the sources left in

def Laws.sifted_steps_same(only, here, ledger, listing, replies, ups):
  match listing:
    case W.Unlisted{_why}:
      {==}
    case W.Listed{+fs}:
      M2.step_same(only, here, ledger, P.sift(fs), fs, replies, ups, sift_roots(fs), sift_named(fs))

# LAW: a plain lock's plan is the same plan
law sifted_plan_same:
  for +only: String
  for +here: String
  for +ledger: Maybe<&2, Book.Book>
  for listing: W.Listing
  for +replies: List<&2, W.Reply>
  for +ups: List<&2, Up.Reply>
  {P.plan(P.world.sift(W.World{W.Args{False{}, only, here}, ledger, listing, replies, ups}))
    == P.plan(W.World{W.Args{False{}, only, here}, ledger, listing, replies, ups}) : P.Plan}

def sifted_plan_same(only, here, ledger, listing, replies, ups):
  match listing:
    case W.Unlisted{_why}:
      {==}
    case W.Listed{+fs}:
      M2.plan_same(only, here, ledger, P.sift(fs), fs, replies, ups, sift_roots(fs), sift_named(fs))

# where the rounds begin

# LAW: once a workspace's plain lock knows no line is stale, it steps as a
# lock of a project of its own does
law fresh_step:
  for fine: Bool
  for +back: U.Back
  for +only: String
  for +here: String
  for +ledger: Maybe<&2, Book.Book>
  for +listing: W.Listing
  for +replies: List<&2, W.Reply>
  for +ups: List<&2, Up.Reply>
  for +rs: List<&2, W.Reply>
  for +us: List<&2, Up.Reply>
  for e: {String.is_empty(U.stale(back,
    W.World{W.Args{False{}, only, here}, ledger, listing, replies, ups})) == fine : Bool}
  {(+bg = U.begin.plain(fine, back, W.World{W.Args{False{}, only, here}, ledger, listing, replies, ups})
      U.step(U.begin.back(bg), W.more(U.begin.world(bg), rs, us)))
    == U.step(back, W.more(W.World{W.Args{False{}, only, here}, ledger, listing, replies, ups}, rs, us))
    : P.Step}

def fresh_step(fine, back, only, here, ledger, listing, replies, ups, rs, us, e):
  match fine:
    case False{}:
      {==}
    case True{}:
      match back:
        case U.Alone{}:
          Laws.sifted_steps_same(only, here, ledger, listing, List.append(&2, W.Reply, replies, rs),
            List.append(&2, Up.Reply, ups, us))
        case U.Back{+book, +spec, +fs, +lock}:
          +after : W.World = W.World{W.Args{False{}, only, here}, ledger, listing,
            List.append(&2, W.Reply, replies, rs), List.append(&2, Up.Reply, ups, us)}
          +why = U.stale(U.Back{book, spec, fs, lock}, after)
          %Equal.sym(Bool, String.is_empty(why), True{}, e)
            : {P.step(P.world.sift(after)) == U.step.plain(_, why, after) : P.Step}
          Laws.sifted_steps_same(only, here, ledger, listing, List.append(&2, W.Reply, replies, rs),
            List.append(&2, Up.Reply, ups, us))

def Laws.begun_steps_same(back, world, rs, us):
  match world:
    case W.World{args, +ledger, +listing, +replies, +ups}:
      match args:
        case W.Args{up, +only, +here}:
          match up:
            case True{}:
              {==}
            case False{}:
              fresh_step(String.is_empty(U.stale(back,
                W.World{W.Args{False{}, only, here}, ledger, listing, replies, ups})), back, only, here,
                ledger, listing, replies, ups, rs, us, {==})

# LAW: and plans as one does
law fresh_plan:
  for fine: Bool
  for +back: U.Back
  for +only: String
  for +here: String
  for +ledger: Maybe<&2, Book.Book>
  for +listing: W.Listing
  for +replies: List<&2, W.Reply>
  for +ups: List<&2, Up.Reply>
  for +rs: List<&2, W.Reply>
  for +us: List<&2, Up.Reply>
  for e: {String.is_empty(U.stale(back,
    W.World{W.Args{False{}, only, here}, ledger, listing, replies, ups})) == fine : Bool}
  {(+bg = U.begin.plain(fine, back, W.World{W.Args{False{}, only, here}, ledger, listing, replies, ups})
      U.plan(U.begin.back(bg), W.more(U.begin.world(bg), rs, us)))
    == U.plan(back, W.more(W.World{W.Args{False{}, only, here}, ledger, listing, replies, ups}, rs, us))
    : P.Plan}

def fresh_plan(fine, back, only, here, ledger, listing, replies, ups, rs, us, e):
  match fine:
    case False{}:
      {==}
    case True{}:
      match back:
        case U.Alone{}:
          sifted_plan_same(only, here, ledger, listing, List.append(&2, W.Reply, replies, rs),
            List.append(&2, Up.Reply, ups, us))
        case U.Back{+book, +spec, +fs, +lock}:
          +after : W.World = W.World{W.Args{False{}, only, here}, ledger, listing,
            List.append(&2, W.Reply, replies, rs), List.append(&2, Up.Reply, ups, us)}
          +why = U.stale(U.Back{book, spec, fs, lock}, after)
          %Equal.sym(Bool, String.is_empty(why), True{}, e)
            : {P.plan(P.world.sift(after)) == U.plan.plain(_, why, after) : P.Plan}
          sifted_plan_same(only, here, ledger, listing, List.append(&2, W.Reply, replies, rs),
            List.append(&2, Up.Reply, ups, us))

def Laws.begun_plan_same(back, world, rs, us):
  match world:
    case W.World{args, +ledger, +listing, +replies, +ups}:
      match args:
        case W.Args{up, +only, +here}:
          match up:
            case True{}:
              {==}
            case False{}:
              fresh_plan(String.is_empty(U.stale(back,
                W.World{W.Args{False{}, only, here}, ledger, listing, replies, ups})), back, only, here,
                ledger, listing, replies, ups, rs, us, {==})

# LAW: a plain lock's packages are the same packages
law sifted_packs_same:
  for +only: String
  for +here: String
  for +ledger: Maybe<&2, Book.Book>
  for listing: W.Listing
  for +replies: List<&2, W.Reply>
  for +ups: List<&2, Up.Reply>
  {P.packs(P.world.sift(W.World{W.Args{False{}, only, here}, ledger, listing, replies, ups}))
    == P.packs(W.World{W.Args{False{}, only, here}, ledger, listing, replies, ups}) : List<&2, L.Pack>}

def sifted_packs_same(only, here, ledger, listing, replies, ups):
  match listing:
    case W.Unlisted{_why}:
      {==}
    case W.Listed{+fs}:
      M2.packs_same(only, here, ledger, P.sift(fs), fs, replies, ups, sift_roots(fs), sift_named(fs))

# LAW: and are, once a lock knows no line is stale
law fresh_packs:
  for fine: Bool
  for +back: U.Back
  for +only: String
  for +here: String
  for +ledger: Maybe<&2, Book.Book>
  for +listing: W.Listing
  for +replies: List<&2, W.Reply>
  for +ups: List<&2, Up.Reply>
  for +rs: List<&2, W.Reply>
  for +us: List<&2, Up.Reply>
  {P.packs(W.more(U.begin.world(U.begin.plain(fine, back,
      W.World{W.Args{False{}, only, here}, ledger, listing, replies, ups})), rs, us))
    == P.packs(W.more(W.World{W.Args{False{}, only, here}, ledger, listing, replies, ups}, rs, us))
    : List<&2, L.Pack>}

def fresh_packs(fine, _back, only, here, ledger, listing, replies, ups, rs, us):
  match fine:
    case False{}:
      {==}
    case True{}:
      sifted_packs_same(only, here, ledger, listing, List.append(&2, W.Reply, replies, rs),
        List.append(&2, Up.Reply, ups, us))

def Laws.begun_packs_same(back, world, rs, us):
  match world:
    case W.World{args, +ledger, +listing, +replies, +ups}:
      match args:
        case W.Args{up, +only, +here}:
          match up:
            case True{}:
              {==}
            case False{}:
              fresh_packs(String.is_empty(U.stale(back,
                W.World{W.Args{False{}, only, here}, ledger, listing, replies, ups})), back, only, here,
                ledger, listing, replies, ups, rs, us)
