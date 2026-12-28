# proofs of laws/PlainLockReadsImporters.bend
import Base
import ../src/check/eq.bend as Eq
import ../src/lock/world.bend as W
import ../src/lock/book.bend as Book
import ../src/lock/up.bend as Up
import ../src/lock/lock.bend as L
import ../src/lock/plan.bend as P
import ../src/ledger/manifest.bend as M
import ../src/pkg/pkg.bend as K
import ../src/ws/up.bend as U
import ../laws/PlainLockReadsImporters.bend as Laws
import ./lemmas/PlainLockShape.bend as M1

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

# what the planner reads of a listing

# LAW: the walk is the same walk
law walk_same:
  for +led: M.Read
  for listing: W.Listing
  for +ns: List<&2, L.Name>
  for +js: List<&2, W.Judged>
  {P.walk.of(led, P.listing.sift(listing), ns, js) == P.walk.of(led, listing, ns, js) : P.Walk}

def walk_same(led, listing, ns, js):
  match listing:
    case W.Unlisted{_why}:
      {==}
    case W.Listed{+fs}:
      %sift_roots(fs)
        : {P.walk.of(led, W.Listed{P.sift(fs)}, ns, js)
          == (+queue = List.append(&2, String, _,
              L.name.hashes(ns, List.append(&2, String, P.roots.named(fs), L.ledger.tools(led))))
            P.walk(P.walk.fuel(queue, ns, js), L.ledger.read(led), ns, js, P.Walk{queue, [], [], ""}))
          : P.Walk}
      %sift_named(fs)
        : {P.walk.of(led, W.Listed{P.sift(fs)}, ns, js)
          == (+queue = List.append(&2, String, P.roots(P.sift(fs)),
              L.name.hashes(ns, List.append(&2, String, _, L.ledger.tools(led))))
            P.walk(P.walk.fuel(queue, ns, js), L.ledger.read(led), ns, js, P.Walk{queue, [], [], ""}))
          : P.Walk}
      {==}

# LAW: the names the project imports are the same names
law named_same:
  for listing: W.Listing
  {P.roots.named(P.listing.files(P.listing.sift(listing))) == P.roots.named(P.listing.files(listing))
    : List<&2, String>}

def named_same(listing):
  match listing:
    case W.Unlisted{_why}:
      {==}
    case W.Listed{+fs}:
      sift_named(fs)

# the questions, and the lock's text, read the listing only through those two

# LAW: the packages a lock asks about are the same
law wants_same:
  for clean: Bool
  for +here: String
  for +led: M.Read
  for +listing: W.Listing
  for +js: List<&2, W.Judged>
  {P.wants.stop(clean, here, led, P.listing.sift(listing), js) == P.wants.stop(clean, here, led, listing, js)
    : List<&2, W.Ask>}

def wants_same(clean, here, led, listing, js):
  match clean:
    case True{}:
      Equal.cong(P.Walk, List<&2, W.Ask>,
        wk => P.wants.gap(String.is_empty(P.need.why(led)), wk, here, L.ledger.read(led),
          M.hub_of(led)),
        P.walk.of(led, P.listing.sift(listing), P.table(led, js), js),
        P.walk.of(led, listing, P.table(led, js), js), walk_same(led, listing, P.table(led, js), js))
    case False{}:
      {==}

# LAW: a walk leaves the same names to ask about
law names_bad_same:
  for clean: Bool
  for +led: M.Read
  for +listing: W.Listing
  for +ns: List<&2, L.Name>
  for +js: List<&2, W.Judged>
  for +packs: List<&2, L.Pack>
  {P.names.wants.bad(clean, led, P.listing.sift(listing), ns, js, packs)
    == P.names.wants.bad(clean, led, listing, ns, js, packs) : List<&2, W.Ask>}

def names_bad_same(clean, led, listing, ns, js, packs):
  match clean:
    case True{}:
      Equal.cong(List<&2, String>, List<&2, W.Ask>,
        rs => P.names.ask(M.hub_of(led), js, P.names.open(ns, js, rs, P.named.far(led, js, packs))),
        P.roots.named(P.listing.files(P.listing.sift(listing))),
        P.roots.named(P.listing.files(listing)), named_same(listing))
    case False{}:
      {==}

law names_walk_same:
  for wk: P.Walk
  for +led: M.Read
  for +listing: W.Listing
  for +ns: List<&2, L.Name>
  for +js: List<&2, W.Judged>
  {P.names.wants.walk(wk, led, P.listing.sift(listing), ns, js)
    == P.names.wants.walk(wk, led, listing, ns, js) : List<&2, W.Ask>}

def names_walk_same(wk, led, listing, ns, js):
  match wk:
    case P.Walk{_queue, +packs, _asks, +bad}:
      names_bad_same(String.is_empty(bad), led, listing, ns, js, packs)

law names_gap_same:
  for clean: Bool
  for +led: M.Read
  for +listing: W.Listing
  for +js: List<&2, W.Judged>
  {P.names.wants.gap(clean, led, P.listing.sift(listing), js) == P.names.wants.gap(clean, led, listing, js)
    : List<&2, W.Ask>}

def names_gap_same(clean, led, listing, js):
  match clean:
    case True{}:
      +ns = P.table(led, js)
      %Equal.sym(P.Walk, P.walk.of(led, P.listing.sift(listing), ns, js), P.walk.of(led, listing, ns, js),
        walk_same(led, listing, ns, js))
        : {P.names.wants.walk(_, led, P.listing.sift(listing), ns, js)
          == P.names.wants.walk(P.walk.of(led, listing, ns, js), led, listing, ns, js)
          : List<&2, W.Ask>}
      names_walk_same(P.walk.of(led, listing, ns, js), led, listing, ns, js)
    case False{}:
      {==}

# LAW: the names a lock asks about are the same
law names_same:
  for clean: Bool
  for +led: M.Read
  for +listing: W.Listing
  for +js: List<&2, W.Judged>
  {P.names.wants.stop(clean, led, P.listing.sift(listing), js) == P.names.wants.stop(clean, led, listing, js)
    : List<&2, W.Ask>}

def names_same(clean, led, listing, js):
  match clean:
    case True{}:
      names_gap_same(String.is_empty(P.need.why(led)), led, listing, js)
    case False{}:
      {==}

# LAW: a walk comes to the same lock, or the same refusal
law doc_bad_same:
  for clean: Bool
  for +bad: String
  for +asks: List<&2, String>
  for +led: M.Read
  for +listing: W.Listing
  for +ns: List<&2, L.Name>
  for +js: List<&2, W.Judged>
  for +packs: List<&2, L.Pack>
  {P.doc.bad(clean, bad, asks, led, P.listing.sift(listing), ns, js, packs)
    == P.doc.bad(clean, bad, asks, led, listing, ns, js, packs) : P.Doc}

def doc_bad_same(clean, bad, asks, led, listing, ns, js, packs):
  match clean:
    case True{}:
      Equal.cong(List<&2, String>, P.Doc,
        rs => (
          +need = List.append(&2, String, rs, P.named.far(led, js, packs))
          +tools = P.reaches(ns, js, L.ledger.tools(led))
          +why = P.why.then(P.names.why(L.ledger.names(led), ns, js, rs, need), _u => P.reaches.why(tools))
          P.doc.named(String.is_empty(why), why, asks, L.name.pairs(ns, need), P.closures(tools), M.hub_of(led), packs,
            L.pins(led))),
        P.roots.named(P.listing.files(P.listing.sift(listing))),
        P.roots.named(P.listing.files(listing)), named_same(listing))
    case False{}:
      {==}

law doc_walk_same:
  for wk: P.Walk
  for +led: M.Read
  for +listing: W.Listing
  for +ns: List<&2, L.Name>
  for +js: List<&2, W.Judged>
  {P.doc.walk(wk, led, P.listing.sift(listing), ns, js) == P.doc.walk(wk, led, listing, ns, js) : P.Doc}

def doc_walk_same(wk, led, listing, ns, js):
  match wk:
    case P.Walk{_queue, +packs, +asks, +bad}:
      doc_bad_same(String.is_empty(bad), bad, asks, led, listing, ns, js, packs)

law doc_gap_same:
  for clean: Bool
  for +gap: String
  for +wk: P.Walk
  for +led: M.Read
  for +listing: W.Listing
  for +ns: List<&2, L.Name>
  for +js: List<&2, W.Judged>
  {P.doc.gap(clean, gap, wk, led, P.listing.sift(listing), ns, js)
    == P.doc.gap(clean, gap, wk, led, listing, ns, js) : P.Doc}

def doc_gap_same(clean, gap, wk, led, listing, ns, js):
  match clean:
    case True{}:
      doc_walk_same(wk, led, listing, ns, js)
    case False{}:
      {==}

# LAW: a lock decides the same
law decide_same:
  for clean: Bool
  for +stop: String
  for +led: M.Read
  for +listing: W.Listing
  for +js: List<&2, W.Judged>
  {P.decide.stop(clean, stop, led, P.listing.sift(listing), js) == P.decide.stop(clean, stop, led, listing, js)
    : P.Doc}

def decide_same(clean, stop, led, listing, js):
  match clean:
    case True{}:
      +ns = P.table(led, js)
      +gap = P.need.why(led)
      %Equal.sym(P.Walk, P.walk.of(led, P.listing.sift(listing), ns, js), P.walk.of(led, listing, ns, js),
        walk_same(led, listing, ns, js))
        : {P.doc.gap(String.is_empty(gap), gap, _, led, P.listing.sift(listing), ns, js)
          == P.doc.gap(String.is_empty(gap), gap, P.walk.of(led, listing, ns, js), led, listing, ns, js)
          : P.Doc}
      doc_gap_same(String.is_empty(gap), gap, P.walk.of(led, listing, ns, js), led, listing, ns, js)
    case False{}:
      {==}

# the step and the plan, for a decision that writes nothing around the lock
# (`M1.bare`), which rewrites no source

# LAW: the plan is the same plan
law plan_same:
  for +nx: Up.Next
  for +listing: W.Listing
  for +replies: List<&2, W.Reply>
  {P.plan.of(M1.bare(nx), P.listing.sift(listing), replies) == P.plan.of(M1.bare(nx), listing, replies)
    : P.Plan}

def plan_same(nx, listing, replies):
  +js = W.judged.of(M1.bare(nx), replies)
  +stop = Up.next.stop(nx)
  Equal.cong(P.Doc, P.Plan, d => P.made(M1.bare(nx), P.fetched(W.replies.of(M1.bare(nx), replies)), js, d),
    P.decide.stop(String.is_empty(stop), stop, Up.next.model(nx), P.listing.sift(listing), js),
    P.decide.stop(String.is_empty(stop), stop, Up.next.model(nx), listing, js),
    decide_same(String.is_empty(stop), stop, Up.next.model(nx), listing, js))

# LAW: with the same questions left, the step is the same step
law pkgs_same:
  for asks: List<&2, W.Ask>
  for names: List<&2, W.Ask>
  for +nx: Up.Next
  for +listing: W.Listing
  for +replies: List<&2, W.Reply>
  {P.step.pkgs(asks, names, M1.bare(nx), P.listing.sift(listing), replies)
    == P.step.pkgs(asks, names, M1.bare(nx), listing, replies) : P.Step}

def pkgs_same(asks, names, nx, listing, replies):
  match asks:
    case _h <> _t:
      {==}
    case []:
      match names:
        case _h <> _t:
          {==}
        case []:
          Equal.cong(P.Plan, P.Step, pl => P.Run{pl},
            P.plan.of(M1.bare(nx), P.listing.sift(listing), replies),
            P.plan.of(M1.bare(nx), listing, replies), plan_same(nx, listing, replies))

# LAW: and the questions are the same questions
law ups_same:
  for ups: List<&2, Up.Ask>
  for +here: String
  for +nx: Up.Next
  for +listing: W.Listing
  for +replies: List<&2, W.Reply>
  {P.step.ups(ups, here, M1.bare(nx), P.listing.sift(listing), replies)
    == P.step.ups(ups, here, M1.bare(nx), listing, replies) : P.Step}

def ups_same(ups, here, nx, listing, replies):
  match ups:
    case _h <> _t:
      {==}
    case []:
      +led = Up.next.model(nx)
      +clean = String.is_empty(Up.next.stop(nx))
      +js = P.scan(W.replies.of(M1.bare(nx), replies))
      %Equal.sym(List<&2, W.Ask>, P.wants.stop(clean, here, led, P.listing.sift(listing), js),
        P.wants.stop(clean, here, led, listing, js), wants_same(clean, here, led, listing, js))
        : {P.step.pkgs(_, P.names.wants.stop(clean, led, P.listing.sift(listing), js), M1.bare(nx),
            P.listing.sift(listing), replies)
          == P.step.pkgs(P.wants.stop(clean, here, led, listing, js),
            P.names.wants.stop(clean, led, listing, js), M1.bare(nx), listing, replies) : P.Step}
      %Equal.sym(List<&2, W.Ask>, P.names.wants.stop(clean, led, P.listing.sift(listing), js),
        P.names.wants.stop(clean, led, listing, js), names_same(clean, led, listing, js))
        : {P.step.pkgs(P.wants.stop(clean, here, led, listing, js), _, M1.bare(nx),
            P.listing.sift(listing), replies)
          == P.step.pkgs(P.wants.stop(clean, here, led, listing, js),
            P.names.wants.stop(clean, led, listing, js), M1.bare(nx), listing, replies) : P.Step}
      pkgs_same(P.wants.stop(clean, here, led, listing, js), P.names.wants.stop(clean, led, listing, js),
        nx, listing, replies)

def Laws.sifted_steps_same(only, here, ledger, listing, replies, ups):
  +ls = listing
  %M1.plain_bare(ledger, ups)
    : {P.step.ups(Up.next.asks(_), here, _, P.listing.sift(ls), replies)
      == P.step.ups(Up.next.asks(_), here, _, ls, replies) : P.Step}
  ups_same(Up.next.asks(W.next.plain(ledger, ups)), here, W.next.plain(ledger, ups), ls, replies)

# LAW: a plain lock's plan is the same plan
law sifted_plan_same:
  for +only: String
  for +here: String
  for +ledger: Maybe<&2, Book.Book>
  for +listing: W.Listing
  for +replies: List<&2, W.Reply>
  for +ups: List<&2, Up.Reply>
  {P.plan(P.world.sift(W.World{W.Args{False{}, only, here}, ledger, listing, replies, ups}))
    == P.plan(W.World{W.Args{False{}, only, here}, ledger, listing, replies, ups}) : P.Plan}

def sifted_plan_same(_only, _here, ledger, listing, replies, ups):
  %M1.plain_bare(ledger, ups)
    : {P.plan.of(_, P.listing.sift(listing), replies) == P.plan.of(_, listing, replies) : P.Plan}
  plan_same(W.next.plain(ledger, ups), listing, replies)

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
  for +listing: W.Listing
  for +replies: List<&2, W.Reply>
  for +ups: List<&2, Up.Reply>
  {P.packs(P.world.sift(W.World{W.Args{False{}, only, here}, ledger, listing, replies, ups}))
    == P.packs(W.World{W.Args{False{}, only, here}, ledger, listing, replies, ups}) : List<&2, L.Pack>}

def sifted_packs_same(_only, _here, ledger, listing, replies, ups):
  +nx = W.next.plain(ledger, ups)
  %M1.plain_bare(ledger, ups)
    : {P.packs.of(_, P.listing.sift(listing), replies) == P.packs.of(_, listing, replies) : List<&2, L.Pack>}
  +js = W.judged.of(M1.bare(nx), replies)
  +ns = P.table(Up.next.model(nx), js)
  Equal.cong(P.Walk, List<&2, L.Pack>, wk => P.walk.packs(wk),
    P.walk.of(Up.next.model(nx), P.listing.sift(listing), ns, js),
    P.walk.of(Up.next.model(nx), listing, ns, js), walk_same(Up.next.model(nx), listing, ns, js))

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
