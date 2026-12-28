# proofs of laws/LockIdempotent.bend
import Base
import ../src/check/eq.bend as Eq
import ../src/check/str.bend as Str
import ../src/lock/plan.bend as P
import ../src/ledger/manifest.bend as M
import ../src/ledger/ignore.bend as I
import ../src/ledger/upgrade.bend as U
import ../src/lock/lock.bend as L
import ../src/lock/world.bend as W
import ../src/lock/up.bend as Up
import ../src/lock/book.bend as Book
import ../src/lock/asks.bend as Asks
import ../src/add/world.bend as A
import ../laws/GitignoreAllowlistIsLedger.bend as L1
import ../laws/LockIdempotent.bend as Laws
import ../laws/LockPinsReadBack.bend as L4
import ../laws/LockReproducible.bend as L2
import ../laws/MatchingNarHashPasses.bend as L3
import ../laws/WrittenLedgerReadsBack.bend as L5
import ../laws/defs/FetchedTrees.bend as D5
import ../laws/defs/LedgerReadsBackPremise.bend as D1
import ../laws/defs/LockInputs.bend as D2
import ../laws/defs/SectionsGivenOnce.bend as D4
import ../laws/defs/WorldAfterLock.bend as D3
import ./LockPinsReadBack.bend as PLockPinsReadBack
import ./WrittenLedgerReadsBack.bend as PWrittenLedgerReadsBack
import ./lemmas/AllowlistLines.bend as M1
import ./lemmas/LockPlannerFacts.bend as M2
import ./lemmas/PlanEffectFacts.bend as M3
import ./lemmas/LockLaysFetched.bend as M6
import ./lemmas/PlainLockShape.bend as M4
import ./lemmas/PlainLockRelocks.bend as M5
import ./lemmas/UpgradeLeavesLedger.bend as V

# Idempotence. A clone that passed weighed to the narHash the ledger records,
# so the same bytes read from BEND_LIB, which are judged as a clone weighed to
# that narHash (`lib_as_clone.src`), pass the same way. Every verdict is what
# it was, so the Inputs are, and `lock_reproducible` gives the rest.

# LAW: a weighed git package that passed was weighed with no reason to refuse
law weighed_passes:
  for why: String
  for +hash: String
  for +manifest: String
  for +ss: List<&2, String>
  for e: {D2.passed(W.git.weighed(why, hash, manifest, ss)) == True{} : Bool}
  {why == "" : String}

def weighed_passes(why, _hash, _manifest, _ss, e):
  match why:
    case SNil{}:
      {==}
    case SCon{h, t}:
      Eq.bit.absurd(&2, {SCon{h, t} == "" : String}, e)

# LAW: a checkout whose NAR hash the ledger agreed with has a NAR hash the
# ledger records, so the ledger's own agrees with it too
law nar_agrees_when_passed:
  for +nar: String
  for +got: String
  for +url: String
  for +rev: String
  for e: {L.nar.why(nar, got, url, rev) == "" : String}
  {L.nar.why(nar, nar, url, rev) == "" : String}

def nar_agrees_when_passed(nar, got, url, rev, e):
  match nar:
    case SNil{}:
      Eq.bit.absurd(&2, {L.nar.why("", "", url, rev) == "" : String},
        Equal.cong(String, Bool, s => String.is_empty(s),
          L.nar.why("", got, url, rev), "", e))
    case SCon{+h, +t}:
      L3.nar_why_agrees(SCon{h, t}, url, rev, {==})

# LAW: a clone that passed is judged as the same bytes read from BEND_LIB
law clone_passed.src:
  for src: L.Src
  for +got: String
  for +hash: String
  for +manifest: String
  for +ss: List<&2, String>
  for e: {D2.passed(W.accept.src(src, W.Clone{got}, hash, manifest, ss)) == True{} : Bool}
  {W.accept.src(src, W.Lib{}, hash, manifest, ss)
    == W.accept.src(src, W.Clone{got}, hash, manifest, ss) : W.Verdict}

def clone_passed.src(src, got, hash, manifest, ss, e):
  match src:
    case L.Hub{}:
      Eq.bit.absurd(&2, {W.accept.src(L.Hub{}, W.Lib{}, hash, manifest, ss)
        == W.accept.src(L.Hub{}, W.Clone{got}, hash, manifest, ss) : W.Verdict}, e)
    case L.Git{+url, +rev, _entry, _root, +nar, _tag}:
      +same = weighed_passes(L.nar.why(nar, got, url, rev), hash, manifest, ss, e)
      Equal.trans(W.Verdict,
        W.git.weighed(L.nar.why(nar, nar, url, rev), hash, manifest, ss),
        W.git.weighed("", hash, manifest, ss),
        W.git.weighed(L.nar.why(nar, got, url, rev), hash, manifest, ss),
        Equal.cong(String, W.Verdict, why => W.git.weighed(why, hash, manifest, ss),
          L.nar.why(nar, nar, url, rev), "",
          nar_agrees_when_passed(nar, got, url, rev, same)),
        Equal.sym(W.Verdict,
          W.git.weighed(L.nar.why(nar, got, url, rev), hash, manifest, ss),
          W.git.weighed("", hash, manifest, ss),
          Equal.cong(String, W.Verdict, why => W.git.weighed(why, hash, manifest, ss),
            L.nar.why(nar, got, url, rev), "", same)))
    case L.Member{_path, _entry}:
      {==}

# LAW: a cloned tree, laid when it passed, is judged as it was
law after.clone_judged:
  for b: Bool
  for +orgs: List<&2, L.Origin>
  for +hub: String
  for +hash: String
  for +got: String
  for +manifest: String
  for +ss: List<&2, String>
  for e: {D2.passed(W.accept(orgs, hub, hash, W.Got{W.Clone{got}, manifest, ss})) == b
    : Bool}
  {W.accept(orgs, hub, hash, D3.after.clone(b, got, manifest, ss))
    == W.accept(orgs, hub, hash, W.Got{W.Clone{got}, manifest, ss}) : W.Verdict}

def after.clone_judged(b, orgs, _hub, hash, got, manifest, ss, e):
  match b:
    case True{}:
      clone_passed.src(L.origin(orgs, hash), got, hash, manifest, ss, e)
    case False{}:
      {==}

# LAW: what the hub served is judged the same, on disk already or not
law served_judged:
  for src: L.Src
  for +now: Bool
  for +was: Bool
  for +hash: String
  for +manifest: String
  for +ss: List<&2, String>
  {W.accept.src(src, W.Served{now}, hash, manifest, ss)
    == W.accept.src(src, W.Served{was}, hash, manifest, ss) : W.Verdict}

def served_judged(src, _now, _was, _hash, _manifest, _ss):
  match src:
    case L.Hub{}:
      {==}
    case L.Git{_url, _rev, _entry, _root, _nar, _tag}:
      {==}
    case L.Member{_path, _entry}:
      {==}

# LAW: one answer, as the next lock reads it, is judged as it was
law after.one_judged:
  for +orgs: List<&2, L.Origin>
  for +hub: String
  for +hash: String
  for a: W.Answer
  {W.accept(orgs, hub, hash, D3.after.one(orgs, hub, hash, a))
    == W.accept(orgs, hub, hash, a) : W.Verdict}

def after.one_judged(orgs, hub, hash, a):
  match a:
    case W.Miss{_why}:
      {==}
    case W.Said{_text}:
      {==}
    case W.Locked{_text}:
      {==}
    case W.Got{how, +manifest, +ss}:
      match how:
        case W.Lib{}:
          {==}
        case W.Clone{+got}:
          after.clone_judged(
            D2.passed(W.accept(orgs, hub, hash, W.Got{W.Clone{got}, manifest, ss})),
            orgs, hub, hash, got, manifest, ss, {==})
        case W.Served{+held}:
          served_judged(L.origin(orgs, hash), Bool.or(held,
            D2.passed(W.accept(orgs, hub, hash, W.Got{W.Served{held}, manifest, ss}))),
            held, hash, manifest, ss)

# LAW: every answer, as the next lock reads it, is judged as it was
law after_judged:
  for +orgs: List<&2, L.Origin>
  for +hub: String
  for rs: List<&2, W.Reply>
  {W.judge(orgs, hub, D3.after.all(orgs, hub, rs)) == W.judge(orgs, hub, rs)
    : List<&2, W.Judged>}

def after_judged(orgs, hub, rs):
  match rs:
    case []:
      {==}
    case W.Reply{+ask, a} <> t:
      Equal.trans(List<&2, W.Judged>,
        W.Judged{W.ask.hash(ask), W.accept(orgs, hub, W.ask.hash(ask),
          D3.after.one(orgs, hub, W.ask.hash(ask), a))}
          <> W.judge(orgs, hub, D3.after.all(orgs, hub, t)),
        W.Judged{W.ask.hash(ask), W.accept(orgs, hub, W.ask.hash(ask), a)}
          <> W.judge(orgs, hub, D3.after.all(orgs, hub, t)),
        W.Judged{W.ask.hash(ask), W.accept(orgs, hub, W.ask.hash(ask), a)}
          <> W.judge(orgs, hub, t),
        Equal.cong(W.Verdict, List<&2, W.Judged>,
          v => W.Judged{W.ask.hash(ask), v}
            <> W.judge(orgs, hub, D3.after.all(orgs, hub, t)),
          W.accept(orgs, hub, W.ask.hash(ask),
            D3.after.one(orgs, hub, W.ask.hash(ask), a)),
          W.accept(orgs, hub, W.ask.hash(ask), a),
          after.one_judged(orgs, hub, W.ask.hash(ask), a)),
        Equal.cong(List<&2, W.Judged>, List<&2, W.Judged>,
          js => W.Judged{W.ask.hash(ask), W.accept(orgs, hub, W.ask.hash(ask), a)} <> js,
          W.judge(orgs, hub, D3.after.all(orgs, hub, t)),
          W.judge(orgs, hub, t),
          after_judged(orgs, hub, t)))

# LAW: an ez.toml beside the lock made from what it read is read as the same
# ledger, when that lock did not refuse
law relocked_same:
  for left: Maybe<&2, Book.Book>
  for led: M.Read
  for stop: String
  for +listing: W.Listing
  for +js: List<&2, W.Judged>
  for on: D4.GivenOnce()
  for er: {W.parsed(left) == led : M.Read}
  for ok: {P.refuses.doc(P.decide(W.Inputs{led, stop, listing, js})) == False{} : Bool}
  {W.parsed(D3.relocked(left, led)) == led : M.Read}

def relocked_same(left, led, stop, _listing, _js, on, er, ok):
  match left:
    case None{}:
      er
    case Some{book}:
      match book:
        case Book.Book{+text, +dir, +pn}:
          match led:
            case M.Good{+mm}:
              L4.relocked_reads(dir, text, pn, mm, er, on(text))
            case M.Bad{+why}:
              match stop:
                case SNil{}:
                  Eq.bit.absurd2(&2, {W.parsed(D3.relocked(Some{Book.Book{text, dir, pn}}, M.Bad{why})) == M.Bad{why}
                    : M.Read}, ok)
                case SCon{_c, _cs}:
                  Eq.bit.absurd2(&2, {W.parsed(D3.relocked(Some{Book.Book{text, dir, pn}}, M.Bad{why})) == M.Bad{why}
                    : M.Read}, ok)

# LAW: a string that is empty is ""
law empty_nil:
  for s: String
  for e: {String.is_empty(s) == True{} : Bool}
  {s == "" : String}

def empty_nil(s, e):
  match s:
    case SNil{}:
      {==}
    case SCon{h, t}:
      Eq.bit.absurd(&2, {SCon{h, t} == "" : String}, e)

# LAW: the target's inputs, with every tree read from BEND_LIB, are the first
# run's
law after_inputs.rest:
  for +nx1: Up.Next
  for +listing: W.Listing
  for +replies: List<&2, W.Reply>
  for es: {Up.next.stop(nx1) == "" : String}
  {W.Inputs{Up.next.model(nx1), "", W.listing.of(nx1, listing),
    W.judge(W.next.origins(nx1), W.next.hub(nx1),
      D3.after.all(W.next.origins(nx1), W.next.hub(nx1), W.replies.of(nx1, replies)))}
    == W.inputs.of(nx1, listing, replies) : W.Inputs}

def after_inputs.rest(nx1, listing, replies, es):
  +o = W.next.origins(nx1)
  +h = W.next.hub(nx1)
  +laid = W.laid.replies(Up.next.trees(nx1), o, h)
  Equal.trans(W.Inputs,
    W.Inputs{Up.next.model(nx1), "", W.listing.of(nx1, listing),
      W.judge(o, h, D3.after.all(o, h, List.append(&2, W.Reply, laid, replies)))},
    W.Inputs{Up.next.model(nx1), "", W.listing.of(nx1, listing),
      List.append(&2, W.Judged, W.judge(o, h, laid), W.judge(o, h, replies))},
    W.inputs.of(nx1, listing, replies),
    Equal.cong(List<&2, W.Judged>, W.Inputs,
      js => W.Inputs{Up.next.model(nx1), "", W.listing.of(nx1, listing), js},
      W.judge(o, h, D3.after.all(o, h, List.append(&2, W.Reply, laid, replies))),
      List.append(&2, W.Judged, W.judge(o, h, laid), W.judge(o, h, replies)),
      Equal.trans(List<&2, W.Judged>,
        W.judge(o, h, D3.after.all(o, h, List.append(&2, W.Reply, laid, replies))),
        W.judge(o, h, List.append(&2, W.Reply, laid, replies)),
        List.append(&2, W.Judged, W.judge(o, h, laid), W.judge(o, h, replies)),
        after_judged(o, h, List.append(&2, W.Reply, laid, replies)),
        M6.judge_append(o, h, laid, replies))),
    Equal.cong(String, W.Inputs,
      s => W.Inputs{Up.next.model(nx1), s, W.listing.of(nx1, listing),
        List.append(&2, W.Judged, W.judge(o, h, laid), W.judge(o, h, replies))},
      "", Up.next.stop(nx1), Equal.sym(String, Up.next.stop(nx1), "", es)))

# LAW: the ledger a plain lock that succeeded leaves is one the next is made
# from as it reads
law plain_after:
  for +ledger: Maybe<&2, Book.Book>
  for +listing: W.Listing
  for +replies: List<&2, W.Reply>
  for +ups: List<&2, Up.Reply>
  for on: D4.GivenOnce()
  for ok: {P.refuses.doc(P.decide(W.inputs.of(W.next.plain(ledger, ups), listing, replies))) == False{} : Bool}
  {W.next.plain(D3.ledger.after(W.next.plain(ledger, ups), ledger), ups)
    == Up.plain(Up.next.model(W.next.plain(ledger, ups))) : Up.Next}

def plain_after(ledger, listing, replies, ups, on, ok):
  +nx = W.next.plain(ledger, ups)
  %M4.plain_bare(ledger, ups)
    : {W.next.plain(D3.relocked(D3.ledger.left(Up.next.edits(_), ledger), Up.next.model(nx)), ups)
      == Up.plain(Up.next.model(nx)) : Up.Next}
  M5.plain_relocks(ledger, ups, on, M5.fine_when_made(nx, listing, replies, ok))

# LAW: and the sources it reads are the committed ones
law plain_listing:
  for +ledger: Maybe<&2, Book.Book>
  for +listing: W.Listing
  for +ups: List<&2, Up.Reply>
  {listing == W.listing.of(W.next.plain(ledger, ups), listing) : W.Listing}

def plain_listing(ledger, listing, ups):
  %M4.plain_bare(ledger, ups) : {listing == W.listing.of(_, listing) : W.Listing}
  {==}

# LAW: the World a plain lock that succeeded leaves has the Inputs it read
law after.laid_inputs:
  for +only: String
  for +here: String
  for +ledger: Maybe<&2, Book.Book>
  for +listing: W.Listing
  for +replies: List<&2, W.Reply>
  for +ups: List<&2, Up.Reply>
  for on: D4.GivenOnce()
  for +ok: {P.refuses(W.World{W.Args{False{}, only, here}, ledger, listing, replies, ups}) == False{} : Bool}
  {W.inputs(D3.after.laid(W.World{W.Args{False{}, only, here}, ledger, listing, replies, ups}))
    == W.inputs(W.World{W.Args{False{}, only, here}, ledger, listing, replies, ups}) : W.Inputs}

def after.laid_inputs(_only, _here, ledger, listing, replies, ups, on, ok):
  +nx = W.next.plain(ledger, ups)
  +later = D3.after.all(W.next.origins(nx), W.next.hub(nx), W.replies.of(nx, replies))
  %Equal.sym(Up.Next, W.next.plain(D3.ledger.after(nx, ledger), ups), Up.plain(Up.next.model(nx)),
    plain_after(ledger, listing, replies, ups, on, ok))
    : {W.inputs.of(_, listing, later) == W.inputs.of(nx, listing, replies) : W.Inputs}
  %Equal.sym(W.Listing, listing, W.listing.of(nx, listing), plain_listing(ledger, listing, ups))
    : {W.Inputs{Up.next.model(nx), "", _, W.judge(W.next.origins(nx), W.next.hub(nx), later)}
      == W.inputs.of(nx, listing, replies) : W.Inputs}
  after_inputs.rest(nx, listing, replies,
    empty_nil(Up.next.stop(nx), M3.mv.stop_empty(nx, listing, replies, ok)))

# LAW: whether or not the lock refused, the World it leaves writes its lock
law after.pick_put:
  for bb: Bool
  for +only: String
  for +here: String
  for +ledger: Maybe<&2, Book.Book>
  for +listing: W.Listing
  for +replies: List<&2, W.Reply>
  for +ups: List<&2, Up.Reply>
  for on: D4.GivenOnce()
  for eb: {P.refuses(W.World{W.Args{False{}, only, here}, ledger, listing, replies, ups}) == bb : Bool}
  {P.put(D3.after.pick(bb, W.World{W.Args{False{}, only, here}, ledger, listing, replies, ups}), "ez.lock.toml")
    == P.put(W.World{W.Args{False{}, only, here}, ledger, listing, replies, ups}, "ez.lock.toml") : P.Wrote}

def after.pick_put(bb, only, here, ledger, listing, replies, ups, on, eb):
  match bb:
    case True{}:
      {==}
    case False{}:
      +ww : W.World = W.World{W.Args{False{}, only, here}, ledger, listing, replies, ups}
      L2.lock_reproducible(D3.after.laid(ww), ww, after.laid_inputs(only, here, ledger, listing, replies, ups, on, eb))

# A plain World's args say no `--upgrade`, and it leaves what a plain lock
# leaves; the other arm contradicts the premise.
def Laws.lock_idempotent(w, e, on):
  match w:
    case W.World{args, +ledger, +listing, +replies, +ups}:
      match args:
        case W.Args{up, +only, +here}:
          match up:
            case True{}:
              Eq.bit.absurd2(&2, {P.put(D3.after(W.World{W.Args{True{}, only, here}, ledger, listing,
                replies, ups}), "ez.lock.toml") == P.put(W.World{W.Args{True{}, only, here}, ledger,
                listing, replies, ups}, "ez.lock.toml") : P.Wrote}, e)
            case False{}:
              after.pick_put(P.refuses(W.World{W.Args{False{}, only, here}, ledger, listing, replies, ups}),
                only, here, ledger, listing, replies, ups, on, {==})

# LAW: a cloned tree, as the next lock reads it, is not one it lays: laid, it
# is read from BEND_LIB, and not laid, it failed
law fresh.clone:
  for b: Bool
  for +orgs: List<&2, L.Origin>
  for +hub: String
  for +hash: String
  for +got: String
  for +manifest: String
  for +ss: List<&2, String>
  for e: {D2.passed(W.accept(orgs, hub, hash, W.Got{W.Clone{got}, manifest, ss})) == b
    : Bool}
  {D5.fresh.one(orgs, hub, hash, D3.after.clone(b, got, manifest, ss)) == []
    : List<&2, String>}

def fresh.clone(b, orgs, hub, hash, got, manifest, ss, e):
  match b:
    case True{}:
      {==}
    case False{}:
      Equal.cong(Bool, List<&2, String>,
        x => Bool.pick(List<&2, String>, x, [hash], []),
        D2.passed(W.accept(orgs, hub, hash, W.Got{W.Clone{got}, manifest, ss})),
        False{}, e)

# LAW: a tree the hub served, not on disk before, is not one it lays either:
# laid, it is on disk, and not laid, it failed
law fresh.served.new:
  for b: Bool
  for +orgs: List<&2, L.Origin>
  for +hub: String
  for +hash: String
  for +manifest: String
  for +ss: List<&2, String>
  for e: {D2.passed(W.accept(orgs, hub, hash, W.Got{W.Served{False{}}, manifest, ss})) == b : Bool}
  {D5.fresh.one(orgs, hub, hash, W.Got{W.Served{b}, manifest, ss}) == [] : List<&2, String>}

def fresh.served.new(b, orgs, hub, hash, manifest, ss, e):
  match b:
    case True{}:
      {==}
    case False{}:
      Equal.cong(Bool, List<&2, String>,
        x => Bool.pick(List<&2, String>, x, [hash], []),
        D2.passed(W.accept(orgs, hub, hash, W.Got{W.Served{False{}}, manifest, ss})),
        False{}, e)

# LAW: nor is any the hub served
law fresh.served:
  for held: Bool
  for +orgs: List<&2, L.Origin>
  for +hub: String
  for +hash: String
  for +manifest: String
  for +ss: List<&2, String>
  {D5.fresh.one(orgs, hub, hash,
    D3.after.one(orgs, hub, hash, W.Got{W.Served{held}, manifest, ss})) == [] : List<&2, String>}

def fresh.served(held, orgs, hub, hash, manifest, ss):
  match held:
    case True{}:
      {==}
    case False{}:
      fresh.served.new(
        D2.passed(W.accept(orgs, hub, hash, W.Got{W.Served{False{}}, manifest, ss})),
        orgs, hub, hash, manifest, ss, {==})

# LAW: no answer, as the next lock reads it, is a tree it lays
law fresh.one_after:
  for +orgs: List<&2, L.Origin>
  for +hub: String
  for +hash: String
  for a: W.Answer
  {D5.fresh.one(orgs, hub, hash, D3.after.one(orgs, hub, hash, a)) == []
    : List<&2, String>}

def fresh.one_after(orgs, hub, hash, a):
  match a:
    case W.Miss{_why}:
      {==}
    case W.Said{_text}:
      {==}
    case W.Locked{_text}:
      {==}
    case W.Got{how, +manifest, +ss}:
      match how:
        case W.Lib{}:
          {==}
        case W.Clone{+got}:
          fresh.clone(
            D2.passed(W.accept(orgs, hub, hash, W.Got{W.Clone{got}, manifest, ss})),
            orgs, hub, hash, got, manifest, ss, {==})
        case W.Served{held}:
          fresh.served(held, orgs, hub, hash, manifest, ss)

# LAW: and none of them is
law fresh.all_after:
  for +orgs: List<&2, L.Origin>
  for +hub: String
  for rs: List<&2, W.Reply>
  {D5.fresh.all(orgs, hub, D3.after.all(orgs, hub, rs)) == [] : List<&2, String>}

def fresh.all_after(orgs, hub, rs):
  match rs:
    case []:
      {==}
    case W.Reply{+ask, a} <> t:
      Equal.trans(List<&2, String>,
        List.append(&2, String,
          D5.fresh.one(orgs, hub, W.ask.hash(ask),
            D3.after.one(orgs, hub, W.ask.hash(ask), a)),
          D5.fresh.all(orgs, hub, D3.after.all(orgs, hub, t))),
        D5.fresh.all(orgs, hub, D3.after.all(orgs, hub, t)),
        [],
        Equal.cong(List<&2, String>, List<&2, String>,
          x => List.append(&2, String, x,
            D5.fresh.all(orgs, hub, D3.after.all(orgs, hub, t))),
          D5.fresh.one(orgs, hub, W.ask.hash(ask),
            D3.after.one(orgs, hub, W.ask.hash(ask), a)),
          [],
          fresh.one_after(orgs, hub, W.ask.hash(ask), a)),
        fresh.all_after(orgs, hub, t))

# LAW: the World a plain lock that succeeded leaves has no tree for the next to
# lay
law relock.plain:
  for +only: String
  for +here: String
  for +ledger: Maybe<&2, Book.Book>
  for +listing: W.Listing
  for +replies: List<&2, W.Reply>
  for +ups: List<&2, Up.Reply>
  for on: D4.GivenOnce()
  for +ok: {P.refuses(W.World{W.Args{False{}, only, here}, ledger, listing, replies, ups}) == False{} : Bool}
  {D5.fresh.origins(D3.after(W.World{W.Args{False{}, only, here}, ledger, listing, replies, ups})) == []
    : List<&2, String>}

def relock.plain(only, here, ledger, listing, replies, ups, on, ok):
  +nx = W.next.plain(ledger, ups)
  +ww : W.World = W.World{W.Args{False{}, only, here}, ledger, listing, replies, ups}
  %Equal.sym(Bool, P.refuses(ww), False{}, ok)
    : {D5.fresh.origins(D3.after.pick(_, ww)) == [] : List<&2, String>}
  %Equal.sym(Up.Next, W.next.plain(D3.ledger.after(nx, ledger), ups), Up.plain(Up.next.model(nx)),
    plain_after(ledger, listing, replies, ups, on, ok))
    : {D5.fresh.all(W.next.origins(_), W.next.hub(_),
        D3.after.all(W.next.origins(nx), W.next.hub(nx), W.replies.of(nx, replies))) == [] : List<&2, String>}
  fresh.all_after(W.next.origins(nx), W.next.hub(nx), W.replies.of(nx, replies))

def Laws.relock_lays_nothing(w, e, ok, on):
  match w:
    case W.World{args, +ledger, +listing, +replies, +ups}:
      match args:
        case W.Args{up, +only, +here}:
          match up:
            case True{}:
              Eq.bit.absurd2(&2, {D5.fresh.origins(D3.after(W.World{W.Args{True{}, only, here}, ledger, listing,
                replies, ups})) == [] : List<&2, String>}, e)
            case False{}:
              relock.plain(only, here, ledger, listing, replies, ups, on, ok)

# The `.gitignore` the first upgrade left is in sync with the ledger it left,
# so the second writes none: it is the file it read, which the first found in
# sync, or the file `I.sync` made, which `I.sync` leaves as it is
# (`Laws.sync_idempotent`), for a ledger whose vendored hashes hold no newline.

# whether the `.gitignore` an upgrade of a ledger model writes, given the one
# it reads, is no write at all, for a ledger whose vendored hashes hold no
# newline
def gi.ok(+model: M.Read, +g: String) -> Bool:
  +ds = D2.ledger.deps(model)
  Bool.or(Bool.not(Str.clear.all(I.vended(ds), '\n')), List.is_empty(&2, Up.Edit, M3.gi.of(model, g)))

# LAW: the file `I.sync` made is in sync, when no vendored hash holds a newline
law g.sync.cv:
  for cv: Bool
  for +dds: List<&2, M.Dep>
  for +ig: String
  for +ecv: {Str.clear.all(I.vended(dds), '\n') == cv : Bool}
  {Bool.or(Bool.not(cv),
    List.is_empty(&2, Up.Edit, Up.edit.if(String.eq(I.sync(dds, I.sync(dds, ig)), I.sync(dds, ig)),
      ".gitignore", I.sync(dds, I.sync(dds, ig)), []))) == True{} : Bool}

def g.sync.cv(cv, dds, ig, ecv):
  match cv:
    case False{}:
      {==}
    case True{}:
      si = Equal.sym(String, I.sync(dds, I.sync(dds, ig)), I.sync(dds, ig), L1.sync_idempotent(dds, ig, ecv))
      %si : {Bool.or(False{}, List.is_empty(&2, Up.Edit, Up.edit.if(String.eq(_, I.sync(dds, ig)),
        ".gitignore", _, []))) == True{} : Bool}
      ns = Equal.sym(Bool, String.eq(I.sync(dds, ig), I.sync(dds, ig)), True{}, Eq.string_eq_self(I.sync(dds, ig)))
      %ns : {Bool.or(False{}, List.is_empty(&2, Up.Edit, Up.edit.if(_, ".gitignore", I.sync(dds, ig), [])))
        == True{} : Bool}
      {==}

# LAW: the allowlist of the file `I.sync` made, or of one it found in sync, is
# in sync
law g.sync.b:
  for b: Bool
  for +dds: List<&2, M.Dep>
  for +ig: String
  for eb: {String.eq(I.sync(dds, ig), ig) == b : Bool}
  {Bool.or(Bool.not(Str.clear.all(I.vended(dds), '\n')),
    List.is_empty(&2, Up.Edit, Up.edit.if(
      String.eq(I.sync(dds, D3.ig.left(Up.edit.if(b, ".gitignore", I.sync(dds, ig), []), ig)),
        D3.ig.left(Up.edit.if(b, ".gitignore", I.sync(dds, ig), []), ig)), ".gitignore",
      I.sync(dds, D3.ig.left(Up.edit.if(b, ".gitignore", I.sync(dds, ig), []), ig)), [])))
    == True{} : Bool}

def g.sync.b(b, dds, ig, eb):
  match b:
    case True{}:
      neb = Equal.sym(Bool, String.eq(I.sync(dds, ig), ig), True{}, eb)
      %neb : {Bool.or(Bool.not(Str.clear.all(I.vended(dds), '\n')),
        List.is_empty(&2, Up.Edit, Up.edit.if(_, ".gitignore", I.sync(dds, ig), []))) == True{} : Bool}
      M2.mv.or_r(Bool.not(Str.clear.all(I.vended(dds), '\n')), True{}, {==})
    case False{}:
      g.sync.cv(Str.clear.all(I.vended(dds), '\n'), dds, ig, {==})

# LAW: whether a pin moved: the ledger it leaves vendors the hashes the
# allowlist was synced with
law g.done:
  for dm: Bool
  for tm: Bool
  for +name: String
  for +entry: String
  for +bin: String
  for +hub: String
  for +hubpa: String
  for +hubpv: String
  for +ds: List<&2, M.Dep>
  for +ts: List<&2, M.Cli>
  for +dds: List<&2, M.Dep>
  for +ss: List<&2, U.Swap>
  for +es: List<&2, U.Swap>
  for +dsy: List<&2, String>
  for +dtr: List<&2, Up.Laid>
  for +tts: List<&2, M.Cli>
  for +tsy: List<&2, String>
  for +ig: String
  for +fs: List<&2, Up.Found>
  for hq: {Bool.pick(List<&2, M.Dep>, dm, ds, dds) == ds : List<&2, M.Dep>}
  {gi.ok(Up.next.model(Up.done(M.Manifest{name, entry, bin, hub, hubpa, hubpv, ds, ts}, Up.Deps{dds, ss, es, dm, dsy,
    dtr, [], ""},
    Up.Tools{tts, tm, tsy, [], ""}, ig, fs)), D3.ig.left(Up.next.edits(Up.done(M.Manifest{name, entry, bin, hub,
      hubpa, hubpv, ds,
      ts}, Up.Deps{dds, ss, es, dm, dsy, dtr, [], ""}, Up.Tools{tts, tm, tsy, [], ""}, ig, fs)), ig)) == True{} : Bool}

def g.done(dm, tm, name, entry, bin, hub, hubpa, hubpv, _ds, ts, dds, _ss, _es, _dsy, _dtr, _tts, _tsy, ig, _fs, hq):
  match dm:
    case True{}:
      g.sync.b(String.eq(I.sync(dds, ig), ig), dds, ig, {==})
    case False{}:
      match tm:
        case True{}:
          g.sync.b(String.eq(I.sync(dds, ig), ig), dds, ig, {==})
        case False{}:
          %hq : {gi.ok(M.Good{M.Manifest{name, entry, bin, hub, hubpa, hubpv, _, ts}},
            D3.ig.left(Up.edit.if(String.eq(I.sync(dds, ig), ig), ".gitignore", I.sync(dds, ig), []), ig))
            == True{} : Bool}
          g.sync.b(String.eq(I.sync(dds, ig), ig), dds, ig, {==})

# LAW: the sources, once they are known
law g.srcs:
  for srcs: Up.Srcs
  for +dm: Bool
  for +tm: Bool
  for +name: String
  for +entry: String
  for +bin: String
  for +hub: String
  for +hubpa: String
  for +hubpv: String
  for +ds: List<&2, M.Dep>
  for +ts: List<&2, M.Cli>
  for +dds: List<&2, M.Dep>
  for +ss: List<&2, U.Swap>
  for +es: List<&2, U.Swap>
  for +dsy: List<&2, String>
  for +dtr: List<&2, Up.Laid>
  for +tts: List<&2, M.Cli>
  for +tsy: List<&2, String>
  for +ig: String
  for hq: {Bool.pick(List<&2, M.Dep>, dm, ds, dds) == ds : List<&2, M.Dep>}
  for se: {String.is_empty(Up.next.stop(Up.got.srcs(srcs, M.Manifest{name, entry, bin, hub, hubpa, hubpv, ds, ts},
    Up.Deps{dds, ss,
      es, dm, dsy, dtr, [], ""}, Up.Tools{tts, tm, tsy, [], ""}, ig))) == True{} : Bool}
  {gi.ok(Up.next.model(Up.got.srcs(srcs, M.Manifest{name, entry, bin, hub, hubpa, hubpv, ds, ts}, Up.Deps{dds, ss, es,
    dm, dsy, dtr,
    [], ""}, Up.Tools{tts, tm, tsy, [], ""}, ig)), D3.ig.left(Up.next.edits(Up.got.srcs(srcs, M.Manifest{name,
      entry, bin, hub, hubpa, hubpv, ds, ts}, Up.Deps{dds, ss, es, dm, dsy, dtr, [], ""}, Up.Tools{tts, tm, tsy, [],
        ""}, ig)),
        ig)) == True{} : Bool}

def g.srcs(srcs, dm, tm, name, entry, bin, hub, hubpa, hubpv, ds, ts, dds, ss, es, dsy, dtr, tts, tsy, ig, hq, se):
  match srcs:
    case Up.Srcs{fs}:
      g.done(dm, tm, name, entry, bin, hub, hubpa, hubpv, ds, ts, dds, ss, es, dsy, dtr, tts, tsy, ig, fs, hq)
    case Up.SrcsWait{ask}:
      Eq.bit.absurd(&2, {gi.ok(Up.next.model(Up.got.srcs(Up.SrcsWait{ask}, M.Manifest{name, entry, bin, hub, hubpa,
        hubpv, ds, ts},
        Up.Deps{dds, ss, es, dm, dsy, dtr, [], ""}, Up.Tools{tts, tm, tsy, [], ""}, ig)),
          D3.ig.left(Up.next.edits(Up.got.srcs(Up.SrcsWait{ask}, M.Manifest{name, entry, bin, hub, hubpa, hubpv, ds,
            ts},
            Up.Deps{dds, ss, es, dm, dsy, dtr, [], ""}, Up.Tools{tts, tm, tsy, [], ""}, ig)), ig)) == True{} : Bool},
              se)
    case Up.SrcsNo{+why}:
      Eq.bit.absurd(&2, {gi.ok(Up.next.model(Up.got.srcs(Up.SrcsNo{why}, M.Manifest{name, entry, bin, hub, hubpa,
        hubpv, ds, ts},
        Up.Deps{dds, ss, es, dm, dsy, dtr, [], ""}, Up.Tools{tts, tm, tsy, [], ""}, ig)),
          D3.ig.left(Up.next.edits(Up.got.srcs(Up.SrcsNo{why}, M.Manifest{name, entry, bin, hub, hubpa, hubpv, ds,
            ts},
            Up.Deps{dds, ss, es, dm, dsy, dtr, [], ""}, Up.Tools{tts, tm, tsy, [], ""}, ig)), ig)) == True{} : Bool},
              M2.mv.halt_clash(why, se))

# LAW: `.gitignore`, once it is known
law g.ignore:
  for said: Up.Said
  for +srcs: Up.Srcs
  for +dm: Bool
  for +tm: Bool
  for +name: String
  for +entry: String
  for +bin: String
  for +hub: String
  for +hubpa: String
  for +hubpv: String
  for +ds: List<&2, M.Dep>
  for +ts: List<&2, M.Cli>
  for +dds: List<&2, M.Dep>
  for +ss: List<&2, U.Swap>
  for +es: List<&2, U.Swap>
  for +dsy: List<&2, String>
  for +dtr: List<&2, Up.Laid>
  for +tts: List<&2, M.Cli>
  for +tsy: List<&2, String>
  for hq: {Bool.pick(List<&2, M.Dep>, dm, ds, dds) == ds : List<&2, M.Dep>}
  for se: {String.is_empty(Up.next.stop(Up.got.ignore(said, srcs, M.Manifest{name, entry, bin, hub, hubpa, hubpv, ds,
    ts},
      Up.Deps{dds, ss, es, dm, dsy, dtr, [], ""}, Up.Tools{tts, tm, tsy, [], ""}))) == True{} : Bool}
  {gi.ok(Up.next.model(Up.got.ignore(said, srcs, M.Manifest{name, entry, bin, hub, hubpa, hubpv, ds, ts}, Up.Deps{dds,
    ss, es, dm,
    dsy, dtr, [], ""}, Up.Tools{tts, tm, tsy, [], ""})), D3.ig.left(Up.next.edits(Up.got.ignore(said, srcs,
      M.Manifest{name, entry, bin, hub, hubpa, hubpv, ds, ts}, Up.Deps{dds, ss, es, dm, dsy, dtr, [], ""},
        Up.Tools{tts, tm, tsy,
        [], ""})), D3.ig.said(said))) == True{} : Bool}

def g.ignore(said, srcs, dm, tm, name, entry, bin, hub, hubpa, hubpv, ds, ts, dds, ss, es, dsy, dtr, tts, tsy, hq, se):
  match said:
    case Up.Said{+ig}:
      g.srcs(srcs, dm, tm, name, entry, bin, hub, hubpa, hubpv, ds, ts, dds, ss, es, dsy, dtr, tts, tsy, ig, hq, se)
    case Up.Unsaid{+why}:
      Eq.bit.absurd(&2, {gi.ok(Up.next.model(Up.got.ignore(Up.Unsaid{why}, srcs, M.Manifest{name, entry, bin, hub,
        hubpa, hubpv, ds,
        ts}, Up.Deps{dds, ss, es, dm, dsy, dtr, [], ""}, Up.Tools{tts, tm, tsy, [], ""})),
          D3.ig.left(Up.next.edits(Up.got.ignore(Up.Unsaid{why}, srcs, M.Manifest{name, entry, bin, hub, hubpa,
            hubpv, ds, ts},
            Up.Deps{dds, ss, es, dm, dsy, dtr, [], ""}, Up.Tools{tts, tm, tsy, [], ""})),
              D3.ig.said(Up.Unsaid{why}))) == True{} : Bool}, M2.mv.halt_clash(why, se))
    case Up.Unasked{ask}:
      Eq.bit.absurd(&2, {gi.ok(Up.next.model(Up.got.ignore(Up.Unasked{ask}, srcs, M.Manifest{name, entry, bin, hub,
        hubpa, hubpv,
        ds, ts}, Up.Deps{dds, ss, es, dm, dsy, dtr, [], ""}, Up.Tools{tts, tm, tsy, [], ""})),
          D3.ig.left(Up.next.edits(Up.got.ignore(Up.Unasked{ask}, srcs, M.Manifest{name, entry, bin, hub, hubpa,
            hubpv, ds, ts},
            Up.Deps{dds, ss, es, dm, dsy, dtr, [], ""}, Up.Tools{tts, tm, tsy, [], ""})),
              D3.ig.said(Up.Unasked{ask}))) == True{} : Bool}, se)

# LAW: the walks, once they are done or refused
law g.pins:
  for dd: Up.Deps
  for tt: Up.Tools
  for +rs: List<&2, Up.Reply>
  for +name: String
  for +entry: String
  for +bin: String
  for +hub: String
  for +hubpa: String
  for +hubpv: String
  for +ds: List<&2, M.Dep>
  for +ts: List<&2, M.Cli>
  for hq: {M2.dstay(dd, ds) == ds : List<&2, M.Dep>}
  for se: {String.is_empty(Up.next.stop(Up.pins(dd, tt, rs, M.Manifest{name, entry, bin, hub, hubpa, hubpv, ds,
      ts}))) == True{} : Bool}
  {gi.ok(Up.next.model(Up.pins(dd, tt, rs, M.Manifest{name, entry, bin, hub, hubpa, hubpv, ds, ts})),
    D3.ig.left(Up.next.edits(Up.pins(dd, tt, rs, M.Manifest{name, entry, bin, hub, hubpa, hubpv, ds, ts})),
      D3.ig.read(rs))) == True{} : Bool}

def g.pins(dd, tt, rs, name, entry, bin, hub, hubpa, hubpv, ds, ts, hq, se):
  match dd tt:
    case Up.Deps{dds, ss, es, dm, dsy, dtr, dasks, SCon{c, cs}} Up.Tools{tts, tm, tsy, tasks, tbad}:
      Eq.bit.absurd(&2, {gi.ok(Up.next.model(Up.pins(Up.Deps{dds, ss, es, dm, dsy, dtr, dasks, SCon{c, cs}},
        Up.Tools{tts, tm, tsy, tasks, tbad}, rs, M.Manifest{name, entry, bin, hub, hubpa, hubpv, ds, ts})),
          D3.ig.left(Up.next.edits(Up.pins(Up.Deps{dds, ss, es, dm, dsy, dtr, dasks, SCon{c, cs}}, Up.Tools{tts, tm,
            tsy, tasks, tbad}, rs, M.Manifest{name, entry, bin, hub, hubpa, hubpv, ds, ts})),
              D3.ig.read(rs))) == True{} : Bool},
              se)
    case Up.Deps{dds, ss, es, dm, dsy, dtr, dasks, SNil{}} Up.Tools{tts, tm, tsy, tasks, SCon{c, cs}}:
      Eq.bit.absurd(&2, {gi.ok(Up.next.model(Up.pins(Up.Deps{dds, ss, es, dm, dsy, dtr, dasks, SNil{}}, Up.Tools{tts,
        tm, tsy, tasks, SCon{c, cs}}, rs, M.Manifest{name, entry, bin, hub, hubpa, hubpv, ds, ts})),
          D3.ig.left(Up.next.edits(Up.pins(Up.Deps{dds, ss, es, dm, dsy, dtr, dasks, SNil{}}, Up.Tools{tts, tm, tsy,
            tasks, SCon{c, cs}}, rs, M.Manifest{name, entry, bin, hub, hubpa, hubpv, ds, ts})),
              D3.ig.read(rs))) == True{} : Bool}, se)
    case Up.Deps{dds, ss, es, dm, dsy, dtr, a <> as, SNil{}} Up.Tools{tts, tm, tsy, tasks, SNil{}}:
      Eq.bit.absurd(&2, {gi.ok(Up.next.model(Up.pins(Up.Deps{dds, ss, es, dm, dsy, dtr, a <> as, SNil{}},
        Up.Tools{tts, tm, tsy, tasks, SNil{}}, rs, M.Manifest{name, entry, bin, hub, hubpa, hubpv, ds, ts})),
          D3.ig.left(Up.next.edits(Up.pins(Up.Deps{dds, ss, es, dm, dsy, dtr, a <> as, SNil{}}, Up.Tools{tts, tm,
            tsy, tasks, SNil{}}, rs, M.Manifest{name, entry, bin, hub, hubpa, hubpv, ds, ts})),
              D3.ig.read(rs))) == True{} : Bool}, se)
    case Up.Deps{dds, ss, es, dm, dsy, dtr, [], SNil{}} Up.Tools{tts, tm, tsy, a <> as, SNil{}}:
      Eq.bit.absurd(&2, {gi.ok(Up.next.model(Up.pins(Up.Deps{dds, ss, es, dm, dsy, dtr, [], SNil{}}, Up.Tools{tts, tm,
        tsy, a <> as, SNil{}}, rs, M.Manifest{name, entry, bin, hub, hubpa, hubpv, ds, ts})),
          D3.ig.left(Up.next.edits(Up.pins(Up.Deps{dds, ss, es, dm, dsy, dtr, [], SNil{}}, Up.Tools{tts, tm, tsy,
            a <> as, SNil{}}, rs, M.Manifest{name, entry, bin, hub, hubpa, hubpv, ds, ts})),
              D3.ig.read(rs))) == True{} : Bool}, se)
    case Up.Deps{+dds, +ss, +es, +dm, +dsy, +dtr, [], SNil{}} Up.Tools{+tts, +tm, +tsy, [], SNil{}}:
      g.ignore(Up.text.said(rs, Up.Ignore{}), Up.ask.srcs(List.is_empty(&2, U.Swap, es), rs), dm, tm,
        name, entry, bin, hub, hubpa, hubpv, ds, ts, dds, ss, es, dsy, dtr, tts, tsy, hq, se)

# LAW: once `--package` is known to name something
law g.known:
  for k: Bool
  for +rs: List<&2, Up.Reply>
  for +only: String
  for +name: String
  for +entry: String
  for +bin: String
  for +hub: String
  for +hubpa: String
  for +hubpv: String
  for +ds: List<&2, M.Dep>
  for +ts: List<&2, M.Cli>
  for se: {String.is_empty(Up.next.stop(Up.known(k, only, rs, M.Manifest{name, entry, bin, hub, hubpa, hubpv, ds,
      ts}))) == True{} : Bool}
  {gi.ok(Up.next.model(Up.known(k, only, rs, M.Manifest{name, entry, bin, hub, hubpa, hubpv, ds, ts})),
    D3.ig.left(Up.next.edits(Up.known(k, only, rs, M.Manifest{name, entry, bin, hub, hubpa, hubpv, ds, ts})),
      D3.ig.read(rs))) == True{} : Bool}

def g.known(k, rs, only, name, entry, bin, hub, hubpa, hubpv, ds, ts, se):
  match k:
    case False{}:
      Eq.bit.absurd(&2, {gi.ok(Up.next.model(Up.known(False{}, only, rs, M.Manifest{name, entry, bin, hub, hubpa,
        hubpv, ds, ts})),
        D3.ig.left(Up.next.edits(Up.known(False{}, only, rs, M.Manifest{name, entry, bin, hub, hubpa, hubpv, ds,
          ts})),
          D3.ig.read(rs))) == True{} : Bool}, M2.mv.halt_clash("ez: no dependency or tool named " ++ only, se))
    case True{}:
      g.pins(Up.deps.walk(rs, only, M.hub.or(hub), ds), Up.tools.walk(rs, only, M.hub.or(hub), ts), rs, name, entry,
        bin, hub, hubpa,
        hubpv,
        ds, ts, M2.dq.all(rs, only, M.hub.or(hub), ds), se)

# LAW: an upgrade that does not stop leaves a `.gitignore` in sync with the
# ledger it leaves, for a ledger whose vendored hashes hold no newline
law g.top:
  for r: M.Read
  for +only: String
  for +rs: List<&2, Up.Reply>
  for se: {String.is_empty(Up.next.stop(Up.next(only, r, rs))) == True{} : Bool}
  {gi.ok(Up.next.model(Up.next(only, r, rs)), D3.ig.left(Up.next.edits(Up.next(only, r, rs)),
    D3.ig.read(rs))) == True{} : Bool}

def g.top(r, only, rs, se):
  match r:
    case M.Bad{why}:
      {==}
    case M.Good{m}:
      match m:
        case M.Manifest{+name, +entry, +bin, +hub, +hubpa, +hubpv, +ds, +ts}:
          g.known(Bool.or(U.known(only, ds), M.tool.known(only, ts)), rs, only, name, entry, bin, hub, hubpa, hubpv,
            ds, ts,
            se)

# ---------------------------------------------------------------------------
# the plan of the second upgrade

# LAW: a decision and its view agree on everything but what they say
law view_model:
  for nx: Up.Next
  {Up.next.model(M2.view(nx)) == Up.next.model(nx) : M.Read}

def view_model(nx):
  match nx:
    case Up.Next{mo, rd, st, ak, tr, vs, sy, ed, fd, dr, sw}:
      {==}

# LAW: what the lock may depend on is the same through the view
law view_inputs:
  for nx: Up.Next
  for listing: W.Listing
  for replies: List<&2, W.Reply>
  {W.inputs.of(M2.view(nx), listing, replies) == W.inputs.of(nx, listing, replies) : W.Inputs}

def view_inputs(nx, _listing, _replies):
  match nx:
    case Up.Next{mo, rd, st, ak, tr, vs, sy, ed, fd, dr, sw}:
      {==}

# LAW: and so is every path a plan leaves: what a person is told writes none
law view_put:
  for nx: Up.Next
  for +cs: List<&2, String>
  for +js: List<&2, W.Judged>
  for d: P.Doc
  for +p: String
  {P.put.plan(P.made(M2.view(nx), cs, js, d), p) == P.put.plan(P.made(nx, cs, js, d), p) : P.Wrote}

def view_put(nx, cs, js, d, p):
  match nx:
    case Up.Next{mo, rd, st, ak, tr, +vs, sy, +ed, +fd, +dr, +sw}:
      match d:
        case P.Doc{+text}:
          Equal.sym(P.Wrote,
            P.put.in(P.says.of(sy, P.lays(cs, vs, js, P.names.lay(L.names.read(text),
              P.edits.of(ed, P.edits.of(Up.edit.sources(fd, sw),
                P.drops.of(dr, [P.Write{P.lockfile(), text}])))))), p),
            P.put.in(P.lays(cs, vs, js, P.names.lay(L.names.read(text),
              P.edits.of(ed, P.edits.of(Up.edit.sources(fd, sw),
                P.drops.of(dr, [P.Write{P.lockfile(), text}]))))), p),
            M3.says_put(sy, P.lays(cs, vs, js, P.names.lay(L.names.read(text),
              P.edits.of(ed, P.edits.of(Up.edit.sources(fd, sw),
                P.drops.of(dr, [P.Write{P.lockfile(), text}]))))), p))
        case P.Stop{_why}:
          {==}

# LAW: a list that is empty is []
law edits_nil:
  for es: List<&2, Up.Edit>
  for e: {List.is_empty(&2, Up.Edit, es) == True{} : Bool}
  {es == [] : List<&2, Up.Edit>}

def edits_nil(es, e):
  match es:
    case []:
      {==}
    case h <> t:
      Eq.bit.absurd(&2, {h <> t == [] : List<&2, Up.Edit>}, e)

# LAW: the second upgrade's lock reads what the first one's did: the ledger
# the first wrote, read, which it decided the target on, no refusal, the
# sources as the first left them, and every tree it read, now from BEND_LIB
law after_inputs:
  for +nx1: Up.Next
  for nx2: Up.Next
  for +g: String
  for +listing: W.Listing
  for +replies: List<&2, W.Reply>
  for e2: {M2.view(nx2) == M3.target(Up.next.model(nx1), g) : Up.Next}
  for es: {Up.next.stop(nx1) == "" : String}
  {W.inputs.of(nx2, W.listing.of(nx1, listing),
    D3.after.all(W.next.origins(nx1), W.next.hub(nx1), W.replies.of(nx1, replies)))
    == W.inputs.of(nx1, listing, replies) : W.Inputs}

def after_inputs(nx1, nx2, g, listing, replies, e2, es):
  Equal.trans(W.Inputs,
    W.inputs.of(nx2, W.listing.of(nx1, listing),
      D3.after.all(W.next.origins(nx1), W.next.hub(nx1), W.replies.of(nx1, replies))),
    W.inputs.of(M3.target(Up.next.model(nx1), g), W.listing.of(nx1, listing),
      D3.after.all(W.next.origins(nx1), W.next.hub(nx1), W.replies.of(nx1, replies))),
    W.inputs.of(nx1, listing, replies),
    Equal.trans(W.Inputs,
      W.inputs.of(nx2, W.listing.of(nx1, listing),
        D3.after.all(W.next.origins(nx1), W.next.hub(nx1), W.replies.of(nx1, replies))),
      W.inputs.of(M2.view(nx2), W.listing.of(nx1, listing),
        D3.after.all(W.next.origins(nx1), W.next.hub(nx1), W.replies.of(nx1, replies))),
      W.inputs.of(M3.target(Up.next.model(nx1), g), W.listing.of(nx1, listing),
        D3.after.all(W.next.origins(nx1), W.next.hub(nx1), W.replies.of(nx1, replies))),
      Equal.sym(W.Inputs,
        W.inputs.of(M2.view(nx2), W.listing.of(nx1, listing),
          D3.after.all(W.next.origins(nx1), W.next.hub(nx1), W.replies.of(nx1, replies))),
        W.inputs.of(nx2, W.listing.of(nx1, listing),
          D3.after.all(W.next.origins(nx1), W.next.hub(nx1), W.replies.of(nx1, replies))),
        view_inputs(nx2, W.listing.of(nx1, listing),
          D3.after.all(W.next.origins(nx1), W.next.hub(nx1), W.replies.of(nx1, replies)))),
      Equal.cong(Up.Next, W.Inputs,
        x => W.inputs.of(x, W.listing.of(nx1, listing),
          D3.after.all(W.next.origins(nx1), W.next.hub(nx1), W.replies.of(nx1, replies))),
        M2.view(nx2), M3.target(Up.next.model(nx1), g), e2)),
    after_inputs.rest(nx1, listing, replies, es))

# LAW: a `.gitignore` write leaves every other path as it was
law gi_put.one:
  for +s: String
  for +p: String
  for wr: P.Wrote
  for ng: {String.eq(".gitignore", p) == False{} : Bool}
  {P.put.one(P.Write{".gitignore", s}, p, wr) == wr : P.Wrote}

def gi_put.one(s, p, wr, ng):
  match wr:
    case P.Kept{}:
      nng = Equal.sym(Bool, String.eq(".gitignore", p), False{}, ng)
      %nng : {Bool.pick(P.Wrote, _, P.Put{s}, P.Kept{}) == P.Kept{} : P.Wrote}
      {==}
    case P.Put{l}:
      {==}

law gi_put.b:
  for b: Bool
  for +s: String
  for +rest: List<&2, P.Effect>
  for +p: String
  for ng: {String.eq(".gitignore", p) == False{} : Bool}
  {P.put.in(P.edits.of(Up.edit.if(b, ".gitignore", s, []), rest), p) == P.put.in(rest, p) : P.Wrote}

def gi_put.b(b, s, rest, p, ng):
  match b:
    case True{}:
      {==}
    case False{}:
      gi_put.one(s, p, P.put.in(rest, p), ng)

# LAW: so does the `.gitignore` an upgrade of a model writes
law gi_put:
  for md: M.Read
  for +g: String
  for +rest: List<&2, P.Effect>
  for +p: String
  for ng: {String.eq(".gitignore", p) == False{} : Bool}
  {P.put.in(P.edits.of(M3.gi.of(md, g), rest), p) == P.put.in(rest, p) : P.Wrote}

def gi_put(md, g, rest, p, ng):
  match md:
    case M.Bad{_why}:
      {==}
    case M.Good{m}:
      match m:
        case M.Manifest{_n, _e, _b, _h, _hpa, _hpv, +ds, _ts}:
          gi_put.b(String.eq(I.sync(ds, g), g), I.sync(ds, g), rest, p, ng)

# LAW: the lock's write leaves every other path as it was
law lock_put:
  for +text: String
  for +p: String
  for nl: {String.eq("ez.lock.toml", p) == False{} : Bool}
  {P.put.in([P.Write{P.lockfile(), text}], p) == P.Kept{} : P.Wrote}

def lock_put(text, p, nl):
  nnl = Equal.sym(Bool, String.eq("ez.lock.toml", p), False{}, nl)
  %nnl : {Bool.pick(P.Wrote, _, P.Put{text}, P.Kept{}) == P.Kept{} : P.Wrote}
  {==}

# LAW: the target's plan writes no path but the lock and `.gitignore`
law target_put:
  for +md: M.Read
  for +g: String
  for +cs: List<&2, String>
  for +js: List<&2, W.Judged>
  for d: P.Doc
  for +p: String
  for ng: {String.eq(".gitignore", p) == False{} : Bool}
  for nl: {String.eq("ez.lock.toml", p) == False{} : Bool}
  {P.put.plan(P.made(M3.target(md, g), cs, js, d), p) == P.Kept{} : P.Wrote}

def target_put(md, g, cs, js, d, p, ng, nl):
  match d:
    case P.Doc{+text}:
      Equal.trans(P.Wrote,
        P.put.in(P.lays(cs, M3.vends.of(md), js,
          P.names.lay(L.names.read(text), P.edits.of(M3.gi.of(md, g), [P.Write{P.lockfile(), text}]))), p),
        P.put.in(P.edits.of(M3.gi.of(md, g), [P.Write{P.lockfile(), text}]), p),
        P.Kept{},
        M3.lays_names_put(cs, M3.vends.of(md), js, L.names.read(text),
          P.edits.of(M3.gi.of(md, g), [P.Write{P.lockfile(), text}]), p),
        Equal.trans(P.Wrote,
          P.put.in(P.edits.of(M3.gi.of(md, g), [P.Write{P.lockfile(), text}]), p),
          P.put.in([P.Write{P.lockfile(), text}], p),
          P.Kept{},
          gi_put(md, g, [P.Write{P.lockfile(), text}], p, ng),
          lock_put(text, p, nl)))
    case P.Stop{_why}:
      {==}

# LAW: and when it writes no `.gitignore`, no path but the lock
law target_put.clean:
  for +md: M.Read
  for +g: String
  for +cs: List<&2, String>
  for +js: List<&2, W.Judged>
  for d: P.Doc
  for +p: String
  for eg: {M3.gi.of(md, g) == [] : List<&2, Up.Edit>}
  for nl: {String.eq("ez.lock.toml", p) == False{} : Bool}
  {P.put.plan(P.made(M3.target(md, g), cs, js, d), p) == P.Kept{} : P.Wrote}

def target_put.clean(md, g, cs, js, d, p, eg, nl):
  match d:
    case P.Doc{+text}:
      neg = Equal.sym(List<&2, Up.Edit>, M3.gi.of(md, g), [], eg)
      %neg : {P.put.plan(P.made(Up.Next{md, False{}, "", [], [], M3.vends.of(md), [], _, [], [], []}, cs, js,
          P.Doc{text}),
          p)
        == P.Kept{} : P.Wrote}
      Equal.trans(P.Wrote,
        P.put.in(P.lays(cs, M3.vends.of(md), js, P.names.lay(L.names.read(text), [P.Write{P.lockfile(), text}])), p),
        P.put.in([P.Write{P.lockfile(), text}], p),
        P.Kept{},
        M3.lays_names_put(cs, M3.vends.of(md), js, L.names.read(text), [P.Write{P.lockfile(), text}], p),
        lock_put(text, p, nl))
    case P.Stop{_why}:
      {==}

# ---------------------------------------------------------------------------
# ez.toml among an upgrade's files

# LAW: what a decision says, which its view leaves out, puts no file among them
law asks_view.of:
  for +ledger: Maybe<&2, Book.Book>
  for nx: Up.Next
  {M2.view(Asks.next(ledger, nx)) == M2.view(Asks.next(ledger, M2.view(nx))) : Up.Next}

def asks_view.of(_ledger, nx):
  match nx:
    case Up.Next{_mo, _mv, _st, _ak, _tr, _vs, _sy, _ed, _fd, _dr, _sw}:
      {==}

# LAW: a decision that is the target through its view is, with ez.toml put
# among its files: the target moves no pin, so none is
law asks_view:
  for +ledger: Maybe<&2, Book.Book>
  for +nx: Up.Next
  for +md: M.Read
  for +g: String
  for e: {M2.view(nx) == M3.target(md, g) : Up.Next}
  {M2.view(Asks.next(ledger, nx)) == M3.target(md, g) : Up.Next}

def asks_view(ledger, nx, md, g, e):
  Equal.trans(Up.Next, M2.view(Asks.next(ledger, nx)), M2.view(Asks.next(ledger, M2.view(nx))), M3.target(md, g),
    asks_view.of(ledger, nx),
    Equal.cong(Up.Next, Up.Next, x => M2.view(Asks.next(ledger, x)), M2.view(nx), M3.target(md, g), e))

# LAW: `.gitignore` is left as the upgrade's other files leave it
law ignore_past_toml:
  for moved: Bool
  for text: Unit -> String
  for +es: List<&2, Up.Edit>
  for +now: String
  {D3.ig.left(Asks.edit.toml(moved, text, es), now) == D3.ig.left(es, now) : String}

def ignore_past_toml(moved, _text, _es, _now):
  match moved:
    case True{}:
      {==}
    case False{}:
      {==}

# LAW: an upgrade that moved no pin leaves the ledger it read, beside the lock
# it wrote
law unmoved_reads:
  for +stop: String
  for +model: M.Read
  for +es: List<&2, Up.Edit>
  for +ledger: Maybe<&2, Book.Book>
  for +listing: W.Listing
  for +js: List<&2, W.Judged>
  for same: {model == W.parsed(ledger) : M.Read}
  for free: {V.toml.free(es) == True{} : Bool}
  for ok: {P.refuses.doc(P.decide(W.Inputs{model, stop, listing, js})) == False{} : Bool}
  for on: D4.GivenOnce()
  {W.parsed(D3.relocked(D3.ledger.left(es, ledger), model)) == model : M.Read}

def unmoved_reads(stop, model, es, ledger, listing, js, same, free, ok, on):
  %Equal.sym(Maybe<&2, Book.Book>, D3.ledger.left(es, ledger), ledger, V.free_left(es, ledger, free))
    : {W.parsed(D3.relocked(_, model)) == model : M.Read}
  relocked_same(ledger, model, stop, listing, js, on, Equal.sym(M.Read, model, W.parsed(ledger), same), ok)

# LAW: the ledger an upgrade that does not refuse leaves reads as the one it
# decided on: as ez.toml written with its asks, beside its pins, when a pin
# moved, and as the ledger it read when none did
law moved_reads:
  for moved: Bool
  for +stop: String
  for model: M.Read
  for +es: List<&2, Up.Edit>
  for +ledger: Maybe<&2, Book.Book>
  for +listing: W.Listing
  for +js: List<&2, W.Judged>
  for at: V.leaves.at(moved, stop, model, W.parsed(ledger))
  for free: {V.toml.free(es) == True{} : Bool}
  for no: {String.is_empty(stop) == True{} : Bool}
  for ok: {P.refuses.doc(P.decide(W.Inputs{model, stop, listing, js})) == False{} : Bool}
  for rb: D1.ReadsBack(Asks.ledger(Asks.written(ledger), A.manifest.of(model)))
  for on: D4.GivenOnce()
  {W.parsed(D3.relocked(D3.ledger.left(Asks.edit.toml(moved,
    _u => Asks.text.read(Asks.written(ledger), model), es), ledger), model)) == model : M.Read}

def moved_reads(moved, stop, model, es, ledger, listing, js, at, free, no, ok, rb, on):
  match moved:
    case True{}:
      match model:
        case M.Good{+mm}:
          L5.asks_read_back_on_disk(Asks.written(ledger), mm, at(no), rb, on)
        case M.Bad{+why}:
          Eq.bit.absurd(&2, {W.parsed(D3.relocked(D3.ledger.left(Asks.edit.toml(True{},
            _u => Asks.text.read(Asks.written(ledger), M.Bad{why}), es), ledger), M.Bad{why})) == M.Bad{why}
            : M.Read}, at(no))
    case False{}:
      unmoved_reads(stop, model, es, ledger, listing, js, at, free, ok, on)

# LAW: so with the decision whole
law leaves_reads:
  for +nx: Up.Next
  for +ledger: Maybe<&2, Book.Book>
  for +listing: W.Listing
  for +replies: List<&2, W.Reply>
  for h: V.leaves(nx, W.parsed(ledger))
  for +ok: {P.refuses.doc(P.decide(W.inputs.of(Asks.next(ledger, nx), listing, replies))) == False{} : Bool}
  for rb: D1.ReadsBack(Asks.ledger(Asks.written(ledger), A.manifest.of(Up.next.model(nx))))
  for on: D4.GivenOnce()
  {W.parsed(D3.ledger.after(Asks.next(ledger, nx), ledger)) == Up.next.model(nx) : M.Read}

def leaves_reads(nx, ledger, listing, replies, h, ok, rb, on):
  (at, free) = h
  moved_reads(Up.next.moved(nx), Up.next.stop(nx), Up.next.model(nx), Up.next.edits(nx), ledger,
    W.listing.of(Asks.next(ledger, nx), listing), W.judged.of(Asks.next(ledger, nx), replies), at, free,
    M3.mv.stop_empty(Asks.next(ledger, nx), listing, replies, ok), ok, rb, on)

# ---------------------------------------------------------------------------
# `ez lock --upgrade`, run again (laws/LockIdempotent.bend)

# the World an upgrade reads, what it decides there, and the `.gitignore` it
# leaves
def u.world(
  +only: String,
  +here: String,
  +ledger: Maybe<&2, Book.Book>,
  +listing: W.Listing,
  +replies: List<&2, W.Reply>,
  +ups: List<&2, Up.Reply>
) -> W.World:
  W.World{W.Args{True{}, only, here}, ledger, listing, replies, ups}

def u.nx(+only: String, +ledger: Maybe<&2, Book.Book>, +ups: List<&2, Up.Reply>) -> Up.Next:
  Asks.next(ledger, Up.next(only, W.parsed(ledger), ups))

def u.gi(+only: String, +ledger: Maybe<&2, Book.Book>, +ups: List<&2, Up.Reply>) -> String:
  D3.ig.left(Up.next.edits(u.nx(only, ledger, ups)), D3.ig.read(ups))

# what the next upgrade decides, on the ledger this one leaves
def u.nx2(+only: String, +ledger: Maybe<&2, Book.Book>, +ups: List<&2, Up.Reply>) -> Up.Next:
  u.nx(only, D3.ledger.after(u.nx(only, ledger, ups), ledger), M2.re(u.gi(only, ledger, ups), ups))

# LAW: an upgrade that does not refuse leaves the World `after.up.laid` says
law u.after:
  for +only: String
  for +here: String
  for +ledger: Maybe<&2, Book.Book>
  for +listing: W.Listing
  for +replies: List<&2, W.Reply>
  for +ups: List<&2, Up.Reply>
  for +ok: {P.refuses(u.world(only, here, ledger, listing, replies, ups)) == False{} : Bool}
  {D3.after(u.world(only, here, ledger, listing, replies, ups))
    == D3.after.up.laid(u.world(only, here, ledger, listing, replies, ups)) : W.World}

def u.after(only, here, ledger, listing, replies, ups, ok):
  +ww = u.world(only, here, ledger, listing, replies, ups)
  %Equal.sym(Bool, P.refuses(ww), False{}, ok) : {D3.after.up.pick(_, ww) == D3.after.up.laid(ww) : W.World}
  {==}

# LAW: it did not stop
law u.se:
  for +only: String
  for +here: String
  for +ledger: Maybe<&2, Book.Book>
  for +listing: W.Listing
  for +replies: List<&2, W.Reply>
  for +ups: List<&2, Up.Reply>
  for +ok: {P.refuses(u.world(only, here, ledger, listing, replies, ups)) == False{} : Bool}
  {String.is_empty(Up.next.stop(Up.next(only, W.parsed(ledger), ups))) == True{} : Bool}

def u.se(only, _here, ledger, listing, replies, ups, ok):
  M3.mv.stop_empty(u.nx(only, ledger, ups), listing, replies, ok)

# LAW: and the next upgrade decides the target of the ledger it leaves
law u.e2:
  for +only: String
  for +here: String
  for +ledger: Maybe<&2, Book.Book>
  for +listing: W.Listing
  for +replies: List<&2, W.Reply>
  for +ups: List<&2, Up.Reply>
  for +ok: {P.refuses(u.world(only, here, ledger, listing, replies, ups)) == False{} : Bool}
  for rb: D1.ReadsBack(Laws.asks.next(u.world(only, here, ledger, listing, replies, ups)))
  for on: D4.GivenOnce()
  {M2.view(u.nx2(only, ledger, ups)) == M3.target(Up.next.model(u.nx(only, ledger, ups)), u.gi(only, ledger, ups))
    : Up.Next}

def u.e2(only, here, ledger, listing, replies, ups, ok, rb, on):
  +nx = Up.next(only, W.parsed(ledger), ups)
  +gi = u.gi(only, ledger, ups)
  +left = D3.ledger.after(u.nx(only, ledger, ups), ledger)
  asks_view(left, Up.next(only, W.parsed(left), M2.re(gi, ups)), Up.next.model(nx), gi,
    Equal.trans(Up.Next, M2.view(Up.next(only, W.parsed(left), M2.re(gi, ups))),
      M2.view(Up.next(only, Up.next.model(nx), M2.re(gi, ups))), M3.target(Up.next.model(nx), gi),
      Equal.cong(M.Read, Up.Next, r => M2.view(Up.next(only, r, M2.re(gi, ups))), W.parsed(left), Up.next.model(nx),
        leaves_reads(nx, ledger, listing, replies, V.next_leaves(only, W.parsed(ledger), ups), ok, rb, on)),
      M2.core(W.parsed(ledger), only, ups, gi, u.se(only, here, ledger, listing, replies, ups, ok))))

# LAW: the lock, run again after an upgrade that did not refuse
law u.idem.ok:
  for +only: String
  for +here: String
  for +ledger: Maybe<&2, Book.Book>
  for +listing: W.Listing
  for +replies: List<&2, W.Reply>
  for +ups: List<&2, Up.Reply>
  for +ok: {P.refuses(u.world(only, here, ledger, listing, replies, ups)) == False{} : Bool}
  for rb: D1.ReadsBack(Laws.asks.next(u.world(only, here, ledger, listing, replies, ups)))
  for on: D4.GivenOnce()
  {P.put(D3.after.up.laid(u.world(only, here, ledger, listing, replies, ups)), "ez.lock.toml")
    == P.put(u.world(only, here, ledger, listing, replies, ups), "ez.lock.toml") : P.Wrote}

def u.idem.ok(only, here, ledger, listing, replies, ups, ok, rb, on):
  +ww = u.world(only, here, ledger, listing, replies, ups)
  L2.lock_reproducible(D3.after.up.laid(ww), ww,
    after_inputs(u.nx(only, ledger, ups), u.nx2(only, ledger, ups), u.gi(only, ledger, ups), listing, replies,
      u.e2(only, here, ledger, listing, replies, ups, ok, rb, on),
      empty_nil(Up.next.stop(u.nx(only, ledger, ups)), u.se(only, here, ledger, listing, replies, ups, ok))))

# LAW: either way
law u.idem:
  for refused: Bool
  for +only: String
  for +here: String
  for +ledger: Maybe<&2, Book.Book>
  for +listing: W.Listing
  for +replies: List<&2, W.Reply>
  for +ups: List<&2, Up.Reply>
  for +e: {P.refuses(u.world(only, here, ledger, listing, replies, ups)) == refused : Bool}
  for rb: D1.ReadsBack(Laws.asks.next(u.world(only, here, ledger, listing, replies, ups)))
  for on: D4.GivenOnce()
  {P.put(D3.after(u.world(only, here, ledger, listing, replies, ups)), "ez.lock.toml")
    == P.put(u.world(only, here, ledger, listing, replies, ups), "ez.lock.toml") : P.Wrote}

def u.idem(refused, only, here, ledger, listing, replies, ups, e, rb, on):
  match refused:
    case True{}:
      %Equal.sym(Bool, P.refuses(u.world(only, here, ledger, listing, replies, ups)), True{}, e)
        : {P.put(D3.after.up.pick(_, u.world(only, here, ledger, listing, replies, ups)), "ez.lock.toml")
          == P.put(u.world(only, here, ledger, listing, replies, ups), "ez.lock.toml") : P.Wrote}
      {==}
    case False{}:
      +ww = u.world(only, here, ledger, listing, replies, ups)
      Equal.trans(P.Wrote, P.put(D3.after(ww), "ez.lock.toml"), P.put(D3.after.up.laid(ww), "ez.lock.toml"),
        P.put(ww, "ez.lock.toml"),
        Equal.cong(W.World, P.Wrote, x => P.put(x, "ez.lock.toml"), D3.after(ww), D3.after.up.laid(ww),
          u.after(only, here, ledger, listing, replies, ups, e)),
        u.idem.ok(only, here, ledger, listing, replies, ups, e, rb, on))

def Laws.upgrade_idempotent(w, u, rb, on):
  match w:
    case W.World{args, +ledger, +listing, +replies, +ups}:
      match args:
        case W.Args{up, +only, +here}:
          match up:
            case False{}:
              Eq.bit.absurd(&2, {P.put(D3.after(W.World{W.Args{False{}, only, here}, ledger, listing, replies, ups}),
                "ez.lock.toml") == P.put(W.World{W.Args{False{}, only, here}, ledger, listing, replies, ups},
                "ez.lock.toml") : P.Wrote}, u)
            case True{}:
              u.idem(P.refuses(u.world(only, here, ledger, listing, replies, ups)), only, here, ledger, listing,
                replies, ups, {==}, rb, on)

# LAW: the ledger the next upgrade leaves is the one it read
law u.settled:
  for +only: String
  for +here: String
  for +ledger: Maybe<&2, Book.Book>
  for +listing: W.Listing
  for +replies: List<&2, W.Reply>
  for +ups: List<&2, Up.Reply>
  for +ok: {P.refuses(u.world(only, here, ledger, listing, replies, ups)) == False{} : Bool}
  for rb: D1.ReadsBack(Laws.asks.next(u.world(only, here, ledger, listing, replies, ups)))
  for on: D4.GivenOnce()
  {Up.next.model(u.nx2(only, ledger, ups)) == Up.next.model(u.nx(only, ledger, ups)) : M.Read}

def u.settled(only, here, ledger, listing, replies, ups, ok, rb, on):
  +nx2 = u.nx2(only, ledger, ups)
  +model = Up.next.model(u.nx(only, ledger, ups))
  Equal.trans(M.Read, Up.next.model(nx2), Up.next.model(M2.view(nx2)), model,
    Equal.sym(M.Read, Up.next.model(M2.view(nx2)), Up.next.model(nx2), view_model(nx2)),
    Equal.cong(Up.Next, M.Read, x => Up.next.model(x), M2.view(nx2), M3.target(model, u.gi(only, ledger, ups)),
      u.e2(only, here, ledger, listing, replies, ups, ok, rb, on)))

# LAW: the model, either way
law u.moves:
  for refused: Bool
  for +only: String
  for +here: String
  for +ledger: Maybe<&2, Book.Book>
  for +listing: W.Listing
  for +replies: List<&2, W.Reply>
  for +ups: List<&2, Up.Reply>
  for +e: {P.refuses(u.world(only, here, ledger, listing, replies, ups)) == refused : Bool}
  for rb: D1.ReadsBack(Laws.asks.next(u.world(only, here, ledger, listing, replies, ups)))
  for on: D4.GivenOnce()
  {P.ledger.next(D3.after(u.world(only, here, ledger, listing, replies, ups)))
    == P.ledger.next(u.world(only, here, ledger, listing, replies, ups)) : M.Read}

def u.moves(refused, only, here, ledger, listing, replies, ups, e, rb, on):
  match refused:
    case True{}:
      %Equal.sym(Bool, P.refuses(u.world(only, here, ledger, listing, replies, ups)), True{}, e)
        : {P.ledger.next(D3.after.up.pick(_, u.world(only, here, ledger, listing, replies, ups)))
          == P.ledger.next(u.world(only, here, ledger, listing, replies, ups)) : M.Read}
      {==}
    case False{}:
      +ww = u.world(only, here, ledger, listing, replies, ups)
      Equal.trans(M.Read, P.ledger.next(D3.after(ww)), P.ledger.next(D3.after.up.laid(ww)), P.ledger.next(ww),
        Equal.cong(W.World, M.Read, x => P.ledger.next(x), D3.after(ww), D3.after.up.laid(ww),
          u.after(only, here, ledger, listing, replies, ups, e)),
        u.settled(only, here, ledger, listing, replies, ups, e, rb, on))

def Laws.reupgrade_moves_nothing(w, u, rb, on):
  match w:
    case W.World{args, +ledger, +listing, +replies, +ups}:
      match args:
        case W.Args{up, +only, +here}:
          match up:
            case False{}:
              Eq.bit.absurd(&2, {P.ledger.next(D3.after(W.World{W.Args{False{}, only, here}, ledger, listing, replies,
                ups})) == P.ledger.next(W.World{W.Args{False{}, only, here}, ledger, listing, replies,
                  ups}) : M.Read}, u)
            case True{}:
              u.moves(P.refuses(u.world(only, here, ledger, listing, replies, ups)), only, here, ledger, listing,
                replies, ups, {==}, rb, on)

# LAW: what the second upgrade's plan leaves at a path, through its view
law u.put:
  for +nx2: Up.Next
  for +listing2: W.Listing
  for +replies2: List<&2, W.Reply>
  for +md: M.Read
  for +g: String
  for +p: String
  for e: {M2.view(nx2) == M3.target(md, g) : Up.Next}
  for ng: {String.eq(".gitignore", p) == False{} : Bool}
  for nl: {String.eq("ez.lock.toml", p) == False{} : Bool}
  {P.put.plan(P.plan.of(nx2, listing2, replies2), p) == P.Kept{} : P.Wrote}

def u.put(nx2, listing2, replies2, md, g, p, e, ng, nl):
  +cs = P.fetched(W.replies.of(nx2, replies2))
  +js = W.judged.of(nx2, replies2)
  +dc = P.decide(W.Inputs{Up.next.model(nx2), Up.next.stop(nx2), W.listing.of(nx2, listing2), js})
  Equal.trans(P.Wrote, P.put.plan(P.made(nx2, cs, js, dc), p), P.put.plan(P.made(M2.view(nx2), cs, js, dc), p),
    P.Kept{},
    Equal.sym(P.Wrote, P.put.plan(P.made(M2.view(nx2), cs, js, dc), p), P.put.plan(P.made(nx2, cs, js, dc), p),
      view_put(nx2, cs, js, dc, p)),
    Equal.trans(P.Wrote, P.put.plan(P.made(M2.view(nx2), cs, js, dc), p),
      P.put.plan(P.made(M3.target(md, g), cs, js, dc), p), P.Kept{},
      Equal.cong(Up.Next, P.Wrote, x => P.put.plan(P.made(x, cs, js, dc), p), M2.view(nx2), M3.target(md, g), e),
      target_put(md, g, cs, js, dc, p, ng, nl)))

# LAW: and when it writes no `.gitignore`
law u.put.clean:
  for +nx2: Up.Next
  for +listing2: W.Listing
  for +replies2: List<&2, W.Reply>
  for +md: M.Read
  for +g: String
  for +p: String
  for e: {M2.view(nx2) == M3.target(md, g) : Up.Next}
  for eg: {M3.gi.of(md, g) == [] : List<&2, Up.Edit>}
  for nl: {String.eq("ez.lock.toml", p) == False{} : Bool}
  {P.put.plan(P.plan.of(nx2, listing2, replies2), p) == P.Kept{} : P.Wrote}

def u.put.clean(nx2, listing2, replies2, md, g, p, e, eg, nl):
  +cs = P.fetched(W.replies.of(nx2, replies2))
  +js = W.judged.of(nx2, replies2)
  +dc = P.decide(W.Inputs{Up.next.model(nx2), Up.next.stop(nx2), W.listing.of(nx2, listing2), js})
  Equal.trans(P.Wrote, P.put.plan(P.made(nx2, cs, js, dc), p), P.put.plan(P.made(M2.view(nx2), cs, js, dc), p),
    P.Kept{},
    Equal.sym(P.Wrote, P.put.plan(P.made(M2.view(nx2), cs, js, dc), p), P.put.plan(P.made(nx2, cs, js, dc), p),
      view_put(nx2, cs, js, dc, p)),
    Equal.trans(P.Wrote, P.put.plan(P.made(M2.view(nx2), cs, js, dc), p),
      P.put.plan(P.made(M3.target(md, g), cs, js, dc), p), P.Kept{},
      Equal.cong(Up.Next, P.Wrote, x => P.put.plan(P.made(x, cs, js, dc), p), M2.view(nx2), M3.target(md, g), e),
      target_put.clean(md, g, cs, js, dc, p, eg, nl)))

# LAW: an `or` of a `not` of True is its right half
law or_not_true:
  for c: Bool
  for +x: Bool
  for ec: {c == True{} : Bool}
  for e: {Bool.or(Bool.not(c), x) == True{} : Bool}
  {x == True{} : Bool}

def or_not_true(c, x, ec, e):
  match c:
    case True{}:
      e
    case False{}:
      Eq.bit.absurd(&2, {x == True{} : Bool}, ec)

def Laws.upgrade_settles(w, u, ok, rb, on):
  match w:
    case W.World{args, +ledger, +listing, +replies, +ups}:
      match args:
        case W.Args{up, +only, +here}:
          match up:
            case False{}:
              Eq.bit.absurd(&2, {P.put(D3.after(W.World{W.Args{False{}, only, here}, ledger, listing, replies, ups}),
                "ez.toml") == P.Kept{} : P.Wrote}, u)
            case True{}:
              +ww = u.world(only, here, ledger, listing, replies, ups)
              +nx = u.nx(only, ledger, ups)
              Equal.trans(P.Wrote, P.put(D3.after(ww), "ez.toml"), P.put(D3.after.up.laid(ww), "ez.toml"), P.Kept{},
                Equal.cong(W.World, P.Wrote, x => P.put(x, "ez.toml"), D3.after(ww), D3.after.up.laid(ww),
                  u.after(only, here, ledger, listing, replies, ups, ok)),
                u.put(u.nx2(only, ledger, ups), W.listing.of(nx, listing),
                  D3.after.all(W.next.origins(nx), W.next.hub(nx), W.replies.of(nx, replies)), Up.next.model(nx),
                  u.gi(only, ledger, ups), "ez.toml", u.e2(only, here, ledger, listing, replies, ups, ok, rb, on),
                  {==}, {==}))

# LAW: the `.gitignore` it leaves is in sync with the ledger it leaves, for a
# ledger whose vendored hashes hold no newline
law u.synced:
  for +only: String
  for +here: String
  for +ledger: Maybe<&2, Book.Book>
  for +listing: W.Listing
  for +replies: List<&2, W.Reply>
  for +ups: List<&2, Up.Reply>
  for +ok: {P.refuses(u.world(only, here, ledger, listing, replies, ups)) == False{} : Bool}
  {gi.ok(Up.next.model(u.nx(only, ledger, ups)), u.gi(only, ledger, ups)) == True{} : Bool}

def u.synced(only, here, ledger, listing, replies, ups, ok):
  +nx = Up.next(only, W.parsed(ledger), ups)
  %Equal.sym(String, u.gi(only, ledger, ups), D3.ig.left(Up.next.edits(nx), D3.ig.read(ups)),
    ignore_past_toml(Up.next.moved(nx), _u => Asks.text.read(Asks.written(ledger), Up.next.model(nx)),
      Up.next.edits(nx), D3.ig.read(ups)))
    : {gi.ok(Up.next.model(nx), _) == True{} : Bool}
  g.top(W.parsed(ledger), only, ups, u.se(only, here, ledger, listing, replies, ups, ok))

def Laws.reupgrade_writes_only_lock(w, p, u, ok, ev, ne, rb, on):
  match w:
    case W.World{args, +ledger, +listing, +replies, +ups}:
      match args:
        case W.Args{up, +only, +here}:
          match up:
            case False{}:
              Eq.bit.absurd(&2, {P.put(D3.after(W.World{W.Args{False{}, only, here}, ledger, listing, replies, ups}),
                p) == P.Kept{} : P.Wrote}, u)
            case True{}:
              +ww = u.world(only, here, ledger, listing, replies, ups)
              +nx = u.nx(only, ledger, ups)
              +gi = u.gi(only, ledger, ups)
              Equal.trans(P.Wrote, P.put(D3.after(ww), p), P.put(D3.after.up.laid(ww), p), P.Kept{},
                Equal.cong(W.World, P.Wrote, x => P.put(x, p), D3.after(ww), D3.after.up.laid(ww),
                  u.after(only, here, ledger, listing, replies, ups, ok)),
                u.put.clean(u.nx2(only, ledger, ups), W.listing.of(nx, listing),
                  D3.after.all(W.next.origins(nx), W.next.hub(nx), W.replies.of(nx, replies)), Up.next.model(nx), gi, p,
                  u.e2(only, here, ledger, listing, replies, ups, ok, rb, on),
                  edits_nil(M3.gi.of(Up.next.model(nx), gi),
                    or_not_true(Str.clear.all(I.vended(D2.ledger.deps(Up.next.model(nx))), '\n'),
                      List.is_empty(&2, Up.Edit, M3.gi.of(Up.next.model(nx), gi)), ev,
                      u.synced(only, here, ledger, listing, replies, ups, ok))),
                  ne))

# LAW: the next upgrade reads each tree this one laid from BEND_LIB
law u.fresh:
  for +only: String
  for +here: String
  for +ledger: Maybe<&2, Book.Book>
  for +listing: W.Listing
  for +replies: List<&2, W.Reply>
  for +ups: List<&2, Up.Reply>
  for +ok: {P.refuses(u.world(only, here, ledger, listing, replies, ups)) == False{} : Bool}
  for rb: D1.ReadsBack(Laws.asks.next(u.world(only, here, ledger, listing, replies, ups)))
  for on: D4.GivenOnce()
  {D5.fresh.origins(D3.after(u.world(only, here, ledger, listing, replies, ups))) == [] : List<&2, String>}

def u.fresh(only, here, ledger, listing, replies, ups, ok, rb, on):
  +ww = u.world(only, here, ledger, listing, replies, ups)
  +nx = u.nx(only, ledger, ups)
  +laid = D3.after.all(W.next.origins(nx), W.next.hub(nx), W.replies.of(nx, replies))
  Equal.trans(List<&2, String>, D5.fresh.origins(D3.after(ww)), D5.fresh.origins(D3.after.up.laid(ww)), [],
    Equal.cong(W.World, List<&2, String>, x => D5.fresh.origins(x), D3.after(ww), D3.after.up.laid(ww),
      u.after(only, here, ledger, listing, replies, ups, ok)),
    Equal.trans(List<&2, String>,
      D5.fresh.all(L.ledger.read(Up.next.model(u.nx2(only, ledger, ups))),
        M.hub_of(Up.next.model(u.nx2(only, ledger, ups))), laid),
      D5.fresh.all(L.ledger.read(Up.next.model(nx)), M.hub_of(Up.next.model(nx)), laid), [],
      Equal.cong(M.Read, List<&2, String>, r => D5.fresh.all(L.ledger.read(r), M.hub_of(r), laid),
        Up.next.model(u.nx2(only, ledger, ups)), Up.next.model(nx),
        u.settled(only, here, ledger, listing, replies, ups, ok, rb, on)),
      fresh.all_after(W.next.origins(nx), W.next.hub(nx), W.replies.of(nx, replies))))

def Laws.reupgrade_lays_nothing(w, u, ok, rb, on):
  match w:
    case W.World{args, +ledger, +listing, +replies, +ups}:
      match args:
        case W.Args{up, +only, +here}:
          match up:
            case False{}:
              Eq.bit.absurd(&2, {D5.fresh.origins(D3.after(W.World{W.Args{False{}, only, here}, ledger, listing,
                  replies,
                ups})) == [] : List<&2, String>}, u)
            case True{}:
              u.fresh(only, here, ledger, listing, replies, ups, ok, rb, on)
