# proofs of laws/DoctorReadsOnce.bend
import Base
import ../src/lock/along.bend as Al
import ../src/lock/book.bend as Book
import ../src/lock/heard.bend as H
import ../src/lock/lock.bend as L
import ../src/lock/plan.bend as P
import ../src/lock/world.bend as W
import ../src/ws/doctor.bend as WD
import ../src/doctor/world.bend as DW
import ../src/doctor/plan.bend as DP
import ../src/doctor/kept.bend as Kept
import ../laws/DoctorReadsOnce.bend as Laws
import ../laws/LockChecksTreesOnce.bend as Once
import ./LockChecksTreesOnce.bend as O

# ---------------------------------------------------------------------------
# the rounds

# LAW: an answer kept is the answer
law of_same:
  for rp: DW.Reply
  {Kept.reply(Kept.of(rp)) == rp : DW.Reply}

def of_same(rp):
  match rp:
    case DW.Reply{ask, answer}:
      match ask:
        case DW.Probe{_name}:
          {==}
        case DW.Lib{_dir}:
          {==}
        case DW.Sources{}:
          {==}
        case DW.Name{_nv}:
          {==}
        case DW.Tree{_a}:
          match answer:
            case DW.Printed{_ok, _text}:
              {==}
            case DW.Listed{_listing}:
              {==}
            case DW.Laid{_manifest, _ss}:
              {==}
            case DW.Away{}:
              {==}
            case DW.Held{_got}:
              {==}

law all_same:
  for rs: List<&2, DW.Reply>
  {Kept.replies(Kept.all(rs)) == rs : List<&2, DW.Reply>}

def all_same(rs):
  match rs:
    case []:
      {==}
    case +h <> +t:
      %Equal.sym(DW.Reply, Kept.reply(Kept.of(h)), h, of_same(h))
        : {_ <> Kept.replies(Kept.all(t)) == h <> t : List<&2, DW.Reply>}
      Equal.cong(List<&2, DW.Reply>, List<&2, DW.Reply>, rest => h <> rest, Kept.replies(Kept.all(t)), t, all_same(t))

# LAW: a lock kept is the lock
law lock_same:
  for got: Maybe<&2, String>
  {Kept.lock.text(Kept.lock.of(got)) == got : Maybe<&2, String>}

def lock_same(got):
  match got:
    case None{}:
      {==}
    case Some{_text}:
      {==}

def Laws.kept_readings_start(world):
  match world:
    case DW.World{+cc, +lib, +ledger, +lock, +rs}:
      %Equal.sym(Maybe<&2, String>, Kept.lock.text(Kept.lock.of(lock)), lock, lock_same(lock))
        : {DW.World{cc, lib, ledger, _, Kept.replies(Kept.all(rs))} == DW.World{cc, lib, ledger, lock, rs} : DW.World}
      Equal.cong(List<&2, DW.Reply>, DW.World, xs => DW.World{cc, lib, ledger, lock, xs}, Kept.replies(Kept.all(rs)),
        rs, all_same(rs))

law replies_append:
  for xs: List<&2, Kept.Reply>
  for +rs: List<&2, DW.Reply>
  {Kept.replies(List.append(&2, Kept.Reply, xs, Kept.all(rs))) == List.append(&2, DW.Reply, Kept.replies(xs), rs)
    : List<&2, DW.Reply>}

def replies_append(xs, rs):
  match xs:
    case []:
      all_same(rs)
    case +h <> +t:
      Equal.cong(List<&2, DW.Reply>, List<&2, DW.Reply>, rest => Kept.reply(h) <> rest,
        Kept.replies(List.append(&2, Kept.Reply, t, Kept.all(rs))), List.append(&2, DW.Reply, Kept.replies(t), rs),
        replies_append(t, rs))

def Laws.kept_readings_grow(kw, rs):
  match kw:
    case Kept.World{+cc, +lib, +ledger, +lock, +ks}:
      Equal.cong(List<&2, DW.Reply>, DW.World, xs => DW.World{cc, lib, ledger, Kept.lock.text(lock), xs},
        Kept.replies(List.append(&2, Kept.Reply, ks, Kept.all(rs))), List.append(&2, DW.Reply, Kept.replies(ks), rs),
        replies_append(ks, rs))

# ---------------------------------------------------------------------------
# the World the lock planner is put to

law heard_append:
  for xs: List<&2, H.Heard>
  for +ys: List<&2, H.Heard>
  {H.replies(List.append(&2, H.Heard, xs, ys)) == List.append(&2, W.Reply, H.replies(xs), H.replies(ys))
    : List<&2, W.Reply>}

def heard_append(xs, ys):
  O.replies_append(xs, ys)

# LAW: a reply kept when it answers a lock question comes ahead of the rest
law tree_ahead:
  for ask: DW.Ask
  for answer: DW.Answer
  for +rest: List<&2, W.Reply>
  {DP.tree.reply(ask, answer, rest) == List.append(&2, W.Reply, DP.tree.reply(ask, answer, []), rest)
    : List<&2, W.Reply>}

def tree_ahead(ask, answer, rest):
  match ask:
    case DW.Probe{_name}:
      {==}
    case DW.Lib{_dir}:
      {==}
    case DW.Sources{}:
      {==}
    case DW.Name{_nv}:
      {==}
    case DW.Tree{_a}:
      match answer:
        case DW.Printed{_ok, _text}:
          {==}
        case DW.Listed{_listing}:
          {==}
        case DW.Laid{_manifest, _ss}:
          {==}
        case DW.Away{}:
          {==}
        case DW.Held{_got}:
          {==}

# LAW: the trees kept are the trees
law trees_same:
  for ks: List<&2, Kept.Reply>
  {H.replies(Kept.trees(ks)) == DP.trees(Kept.replies(ks)) : List<&2, W.Reply>}

def trees_same(ks):
  match ks:
    case []:
      {==}
    case h <> +t:
      match h:
        case Kept.Tree{+ask, +manifest, +ss, _texts, _sifted}:
          Equal.cong(List<&2, W.Reply>, List<&2, W.Reply>,
            rest => W.Reply{ask, W.Got{DP.tree.how(DP.ask.src(ask)), manifest, ss}} <> rest,
            H.replies(Kept.trees(t)), DP.trees(Kept.replies(t)), trees_same(t))
        case Kept.Other{rp}:
          match rp:
            case DW.Reply{+ask, +answer}:
              +own = DP.tree.reply(ask, answer, [])
              %Equal.sym(List<&2, W.Reply>, H.replies(List.append(&2, H.Heard, H.all(own), Kept.trees(t))),
                List.append(&2, W.Reply, H.replies(H.all(own)), H.replies(Kept.trees(t))),
                heard_append(H.all(own), Kept.trees(t)))
                : {_ == DP.tree.reply(ask, answer, DP.trees(Kept.replies(t))) : List<&2, W.Reply>}
              %Equal.sym(List<&2, W.Reply>, H.replies(H.all(own)), own, O.all_same(own))
                : {List.append(&2, W.Reply, _, H.replies(Kept.trees(t)))
                  == DP.tree.reply(ask, answer, DP.trees(Kept.replies(t))) : List<&2, W.Reply>}
              %Equal.sym(List<&2, W.Reply>, H.replies(Kept.trees(t)), DP.trees(Kept.replies(t)), trees_same(t))
                : {List.append(&2, W.Reply, own, _) == DP.tree.reply(ask, answer, DP.trees(Kept.replies(t)))
                  : List<&2, W.Reply>}
              Equal.sym(List<&2, W.Reply>, DP.tree.reply(ask, answer, DP.trees(Kept.replies(t))),
                List.append(&2, W.Reply, own, DP.trees(Kept.replies(t))),
                tree_ahead(ask, answer, DP.trees(Kept.replies(t))))

# LAW: the lock kept answers with its text
law lock_heard:
  for lock: Kept.Lock
  {H.reply(Kept.lock.heard(lock)) == W.Reply{W.Lock{}, W.Locked{DP.lock.text(Kept.lock.text(lock))}} : W.Reply}

def lock_heard(lock):
  match lock:
    case Kept.Lock{text, _locked, _names, _came, _is_locked, _is_names, _is_came}:
      match text:
        case None{}:
          {==}
        case Some{_t}:
          {==}

# LAW: and what it took along is what its text says it did
law lock_came:
  for lock: Kept.Lock
  {DP.lock.came(Kept.lock.text(lock)) == Kept.lock.came(lock) : List<&2, Al.Came>}

def lock_came(lock):
  match lock:
    case Kept.Lock{_text, _locked, _names, _came, _is_locked, _is_names, is_came}:
      is_came

# LAW: so the lock planner is put to the same World
law relock_same:
  for +ledger: Maybe<&2, Book.Book>
  for +lock: Kept.Lock
  for +ks: List<&2, Kept.Reply>
  for +fs: List<&2, W.Source>
  {H.world(Kept.relock(ledger, lock, ks, fs))
    == DP.relock.world(ledger, Kept.lock.text(lock), W.Listed{fs}, Kept.replies(ks)) : W.World}

def relock_same(ledger, lock, ks, fs):
  +rs = Kept.replies(ks)
  +mine : List<&2, H.Heard> = Kept.lock.heard(lock) <> H.all(DP.held(rs))
  +asked : W.Reply = W.Reply{W.Lock{}, W.Locked{DP.lock.text(Kept.lock.text(lock))}}
  %Equal.sym(List<&2, Al.Came>, DP.lock.came(Kept.lock.text(lock)), Kept.lock.came(lock), lock_came(lock))
    : {H.world(Kept.relock(ledger, lock, ks, fs))
      == W.World{W.Args{False{}, "", ""}, Al.ledger(ledger, _), W.Listed{P.sift(fs)},
        List.append(&2, W.Reply, DP.trees(rs), asked <> DP.held(rs)), []} : W.World}
  Equal.cong(List<&2, W.Reply>, W.World,
    xs => W.World{W.Args{False{}, "", ""}, Al.ledger(ledger, Kept.lock.came(lock)), W.Listed{P.sift(fs)}, xs, []},
    H.replies(List.append(&2, H.Heard, Kept.trees(ks), mine)),
    List.append(&2, W.Reply, DP.trees(rs), asked <> DP.held(rs)),
    (%Equal.sym(List<&2, W.Reply>, H.replies(List.append(&2, H.Heard, Kept.trees(ks), mine)),
      List.append(&2, W.Reply, H.replies(Kept.trees(ks)), H.replies(mine)), heard_append(Kept.trees(ks), mine))
      : {_ == List.append(&2, W.Reply, DP.trees(rs), asked <> DP.held(rs)) : List<&2, W.Reply>}
    %Equal.sym(List<&2, W.Reply>, H.replies(Kept.trees(ks)), DP.trees(rs), trees_same(ks))
      : {List.append(&2, W.Reply, _, H.replies(mine)) == List.append(&2, W.Reply, DP.trees(rs), asked <> DP.held(rs))
        : List<&2, W.Reply>}
    %Equal.sym(W.Reply, H.reply(Kept.lock.heard(lock)), asked, lock_heard(lock))
      : {List.append(&2, W.Reply, DP.trees(rs), _ <> H.replies(H.all(DP.held(rs))))
        == List.append(&2, W.Reply, DP.trees(rs), asked <> DP.held(rs)) : List<&2, W.Reply>}
    Equal.cong(List<&2, W.Reply>, List<&2, W.Reply>, xs => List.append(&2, W.Reply, DP.trees(rs), asked <> xs),
      H.replies(H.all(DP.held(rs))), DP.held(rs), O.all_same(DP.held(rs)))))

# LAW: and asks the same
law asked_same:
  for +ledger: Maybe<&2, Book.Book>
  for +lock: Kept.Lock
  for +ks: List<&2, Kept.Reply>
  for +fs: List<&2, W.Source>
  {H.asked(Kept.relock(ledger, lock, ks, fs))
    == P.open(DP.relock.world(ledger, Kept.lock.text(lock), W.Listed{fs}, Kept.replies(ks))) : P.Open}

def asked_same(ledger, lock, ks, fs):
  %relock_same(ledger, lock, ks, fs)
    : {H.asked(Kept.relock(ledger, lock, ks, fs)) == P.open(_) : P.Open}
  Once.kept_checks_ask(Kept.relock(ledger, lock, ks, fs))

# LAW: and decides the same
law decided_same:
  for +ledger: Maybe<&2, Book.Book>
  for +lock: Kept.Lock
  for +ks: List<&2, Kept.Reply>
  for +fs: List<&2, W.Source>
  {H.decided(Kept.relock(ledger, lock, ks, fs))
    == P.decided(DP.relock.world(ledger, Kept.lock.text(lock), W.Listed{fs}, Kept.replies(ks))) : P.Doc}

def decided_same(ledger, lock, ks, fs):
  %relock_same(ledger, lock, ks, fs)
    : {H.decided(Kept.relock(ledger, lock, ks, fs)) == P.decided(_) : P.Doc}
  Once.kept_checks_decide(Kept.relock(ledger, lock, ks, fs))

# ---------------------------------------------------------------------------
# what is asked and said

# the World a kept one is, by its parts
def dw(
  cc: String,
  lib: String,
  ledger: Maybe<&2, Book.Book>,
  lock: Kept.Lock,
  ks: List<&2, Kept.Reply>
) -> DW.World:
  DW.World{cc, lib, ledger, Kept.lock.text(lock), Kept.replies(ks)}

# LAW: the lock planner's questions are the same
law trees_heard_same:
  for got: DW.Heard
  for +ledger: Maybe<&2, Book.Book>
  for +lock: Kept.Lock
  for +ks: List<&2, Kept.Reply>
  {Kept.trees.heard(got, ledger, lock, ks)
    == DP.trees.heard(got, ledger, Kept.lock.text(lock), Kept.replies(ks)) : List<&2, DW.Ask>}

def trees_heard_same(got, ledger, lock, ks):
  match got:
    case DW.Open{}:
      {==}
    case DW.Heard{answer}:
      match answer:
        case DW.Printed{_ok, _text}:
          {==}
        case DW.Laid{_manifest, _ss}:
          {==}
        case DW.Away{}:
          {==}
        case DW.Held{_got}:
          {==}
        case DW.Listed{listing}:
          match listing:
            case W.Unlisted{_why}:
              {==}
            case W.Listed{+fs}:
              Equal.cong(P.Open, List<&2, DW.Ask>, open => DP.trees.open(open),
                H.asked(Kept.relock(ledger, lock, ks, fs)),
                P.open(DP.relock.world(ledger, Kept.lock.text(lock), W.Listed{fs}, Kept.replies(ks))),
                asked_same(ledger, lock, ks, fs))

law trees_of_same:
  for text: Maybe<&2, String>
  for +ledger: Maybe<&2, Book.Book>
  for +lock: Kept.Lock
  for +ks: List<&2, Kept.Reply>
  {Kept.trees.of(text, ledger, lock, ks)
    == DP.trees.of(ledger, text, Kept.lock.text(lock), Kept.replies(ks)) : List<&2, DW.Ask>}

def trees_of_same(text, ledger, lock, ks):
  match text:
    case None{}:
      {==}
    case Some{_t}:
      trees_heard_same(DW.heard(Kept.replies(ks), DW.Sources{}), ledger, lock, ks)

# LAW: and so is the lock check's line
law fresh_heard_same:
  for got: DW.Heard
  for +cc: String
  for +lib: String
  for +ledger: Maybe<&2, Book.Book>
  for +lock: Kept.Lock
  for +ks: List<&2, Kept.Reply>
  for +text: String
  {Kept.fresh.heard(got, ledger, lock, ks, text) == DP.fresh.heard(got, dw(cc, lib, ledger, lock, ks), text)
    : List<&2, DP.Note>}

def fresh_heard_same(got, cc, lib, ledger, lock, ks, text):
  match got:
    case DW.Open{}:
      {==}
    case DW.Heard{answer}:
      match answer:
        case DW.Printed{_ok, _text}:
          {==}
        case DW.Laid{_manifest, _ss}:
          {==}
        case DW.Away{}:
          {==}
        case DW.Held{_got}:
          {==}
        case DW.Listed{listing}:
          match listing:
            case W.Unlisted{_why}:
              {==}
            case W.Listed{+fs}:
              +hw = Kept.relock(ledger, lock, ks, fs)
              +lw = DP.relock.world(ledger, Kept.lock.text(lock), W.Listed{fs}, Kept.replies(ks))
              %asked_same(ledger, lock, ks, fs)
                : {[DP.fresh.open(H.asked(hw), _u => H.decided(hw), text)]
                  == [DP.fresh.open(_, _u => P.decided(lw), text)] : List<&2, DP.Note>}
              Equal.cong(P.Doc, List<&2, DP.Note>, doc => [DP.fresh.open(H.asked(hw), _u => doc, text)],
                H.decided(hw), P.decided(lw), decided_same(ledger, lock, ks, fs))

law fresh_same:
  for text: Maybe<&2, String>
  for +cc: String
  for +lib: String
  for +ledger: Maybe<&2, Book.Book>
  for +lock: Kept.Lock
  for +ks: List<&2, Kept.Reply>
  {Kept.fresh.notes(text, ledger, lock, ks) == DP.fresh.notes(text, dw(cc, lib, ledger, lock, ks))
    : List<&2, DP.Note>}

def fresh_same(text, cc, lib, ledger, lock, ks):
  match text:
    case None{}:
      {==}
    case Some{+t}:
      fresh_heard_same(DW.heard(Kept.replies(ks), DW.Sources{}), cc, lib, ledger, lock, ks, t)

# ---------------------------------------------------------------------------
# the step

# LAW: the questions left open are the same
law wants_same:
  for +cc: String
  for +lib: String
  for +ledger: Maybe<&2, Book.Book>
  for lock: Kept.Lock
  for +ks: List<&2, Kept.Reply>
  {Kept.wants(Kept.World{cc, lib, ledger, lock, ks}) == DP.wants(dw(cc, lib, ledger, lock, ks)) : List<&2, DW.Ask>}

def wants_same(cc, lib, ledger, lock, ks):
  match lock:
    case Kept.Lock{+text, +locked, +names, +came, +is_locked, +is_names, +is_came}:
      +rs = Kept.replies(ks)
      +led = DP.ledger.seen(DW.read.of(ledger))
      +lk : Kept.Lock = Kept.Lock{text, locked, names, came, is_locked, is_names, is_came}
      %Equal.sym(DP.Locked, DP.locked.of(text), locked, is_locked)
        : {Kept.wants(Kept.World{cc, lib, ledger, lk, ks})
          == DP.open(List.append(&2, DW.Ask, DP.asks.lines(led, cc, lib, _, DP.lock.names(text)),
            DP.trees.of(ledger, text, text, rs)), rs) : List<&2, DW.Ask>}
      %Equal.sym(List<&2, L.Name>, DP.lock.names(text), names, is_names)
        : {Kept.wants(Kept.World{cc, lib, ledger, lk, ks})
          == DP.open(List.append(&2, DW.Ask, DP.asks.lines(led, cc, lib, locked, _),
            DP.trees.of(ledger, text, text, rs)), rs) : List<&2, DW.Ask>}
      Equal.cong(List<&2, DW.Ask>, List<&2, DW.Ask>,
        ts => DP.open(List.append(&2, DW.Ask, DP.asks.lines(led, cc, lib, locked, names), ts), rs),
        Kept.trees.of(text, ledger, lk, ks), DP.trees.of(ledger, text, text, rs), trees_of_same(text, ledger, lk, ks))

# LAW: and so are the lines before the imports' reports
law head_same:
  for +cc: String
  for +lib: String
  for +ledger: Maybe<&2, Book.Book>
  for lock: Kept.Lock
  for +ks: List<&2, Kept.Reply>
  {Kept.head(Kept.World{cc, lib, ledger, lock, ks})
    == DP.head.notes(DP.ledger.seen(DW.read.of(ledger)), cc, lib, Kept.lock.text(lock), Kept.replies(ks),
      DP.checked(dw(cc, lib, ledger, lock, ks))) : List<&2, DP.Note>}

def head_same(cc, lib, ledger, lock, ks):
  match lock:
    case Kept.Lock{+text, +locked, +names, +came, +is_locked, +is_names, +is_came}:
      +rs = Kept.replies(ks)
      +led = DP.ledger.seen(DW.read.of(ledger))
      +lk : Kept.Lock = Kept.Lock{text, locked, names, came, is_locked, is_names, is_came}
      %Equal.sym(DP.Locked, DP.locked.of(text), locked, is_locked)
        : {Kept.head(Kept.World{cc, lib, ledger, lk, ks})
          == DP.head.lines(led, cc, lib, _, DP.lock.names(text), rs, DP.fresh.notes(text, dw(cc, lib, ledger, lk, ks)))
          : List<&2, DP.Note>}
      %Equal.sym(List<&2, L.Name>, DP.lock.names(text), names, is_names)
        : {Kept.head(Kept.World{cc, lib, ledger, lk, ks})
          == DP.head.lines(led, cc, lib, locked, _, rs, DP.fresh.notes(text, dw(cc, lib, ledger, lk, ks)))
          : List<&2, DP.Note>}
      Equal.cong(List<&2, DP.Note>, List<&2, DP.Note>, cs => DP.head.lines(led, cc, lib, locked, names, rs, cs),
        Kept.fresh.notes(text, ledger, lk, ks), DP.fresh.notes(text, dw(cc, lib, ledger, lk, ks)),
        fresh_same(text, cc, lib, ledger, lk, ks))

# LAW: so the plan is the same
law plan_same:
  for back: WD.Back
  for +cc: String
  for +lib: String
  for +ledger: Maybe<&2, Book.Book>
  for +lock: Kept.Lock
  for +ks: List<&2, Kept.Reply>
  {Kept.plan(back, Kept.World{cc, lib, ledger, lock, ks}) == WD.plan(back, dw(cc, lib, ledger, lock, ks)) : P.Plan}

def plan_same(back, cc, lib, ledger, lock, ks):
  match back:
    case WD.Alone{}:
      +w = dw(cc, lib, ledger, lock, ks)
      +led = DP.ledger.seen(DW.read.of(ledger))
      +mine = Kept.head(Kept.World{cc, lib, ledger, lock, ks})
      +theirs = DP.head.notes(led, cc, lib, Kept.lock.text(lock), Kept.replies(ks), DP.checked(w))
      Equal.cong(List<&2, DP.Note>, P.Plan,
        ns => DP.plan.notes(List.append(&2, DP.Note, ns, DP.imports.notes(led, DW.sources(w)))), mine, theirs,
        head_same(cc, lib, ledger, lock, ks))
    case WD.Back{+book, +found, +why}:
      +w = dw(cc, lib, ledger, lock, ks)
      +led = DP.ledger.seen(DW.read.of(ledger))
      +mine = Kept.head(Kept.World{cc, lib, ledger, lock, ks})
      +theirs = DP.head.notes(led, cc, lib, Kept.lock.text(lock), Kept.replies(ks), DP.checked(w))
      Equal.cong(List<&2, DP.Note>, P.Plan,
        ns => DP.plan.notes(List.append(&2, DP.Note, ns, WD.tail(why, book, found, w))), mine, theirs,
        head_same(cc, lib, ledger, lock, ks))

# LAW: and the step runs it when nothing is left to ask
law asks_same:
  for asks: List<&2, DW.Ask>
  for +a: P.Plan
  for +b: P.Plan
  for e: {a == b : P.Plan}
  {DP.step.asks(asks, _u => a) == DP.step.asks(asks, _u => b) : DP.Step}

def asks_same(asks, a, b, e):
  Equal.cong(P.Plan, DP.Step, pl => DP.step.asks(asks, _u => pl), a, b, e)

law step_same:
  for +back: WD.Back
  for +cc: String
  for +lib: String
  for +ledger: Maybe<&2, Book.Book>
  for +lock: Kept.Lock
  for +ks: List<&2, Kept.Reply>
  {Kept.step(back, Kept.World{cc, lib, ledger, lock, ks}) == WD.step(back, dw(cc, lib, ledger, lock, ks)) : DP.Step}

def step_same(back, cc, lib, ledger, lock, ks):
  +kw : Kept.World = Kept.World{cc, lib, ledger, lock, ks}
  +w = dw(cc, lib, ledger, lock, ks)
  %wants_same(cc, lib, ledger, lock, ks)
    : {DP.step.asks(Kept.wants(kw), _u => Kept.plan(back, kw)) == DP.step.asks(_, _u => WD.plan(back, w)) : DP.Step}
  asks_same(Kept.wants(kw), Kept.plan(back, kw), WD.plan(back, w), plan_same(back, cc, lib, ledger, lock, ks))

def Laws.kept_readings_step(back, kw):
  match kw:
    case Kept.World{+cc, +lib, +ledger, +lock, +ks}:
      step_same(back, cc, lib, ledger, lock, ks)
