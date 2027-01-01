# proofs of laws/PublishNeedsCurrentLock.bend
import Base
import ../src/pkg/pkg.bend as K
import ../src/pub/world.bend as PW
import ../src/pub/plan.bend as PP
import ../src/doctor/world.bend as DW
import ../src/doctor/plan.bend as DP
import ../src/doctor/kept.bend as Kept
import ../src/check/eq.bend as Eq
import ./DoctorReadsOnce.bend as Once
import ../laws/PublishNeedsCurrentLock.bend as Laws

# LAW: a lock that was answered unfit goes no further than the refusal
law unfit_answer:
  for a: PW.Answer
  for +w: PW.World
  for e: {PP.fit.answer(a) == False{} : Bool}
  {PP.hubward.v(PP.decide.answer(a, w)) == False{} : Bool}

def unfit_answer(a, w, e):
  match a:
    case PW.Unfit{lines}:
      match lines:
        case []:
          Eq.bit.absurd2(&2, {PP.hubward.v(PP.decide.answer(PW.Unfit{[]}, w)) == False{} : Bool}, e)
        case _h <> _t:
          {==}
    case PW.Told{_t}:
      {==}
    case PW.Ran{_ok, _text}:
      {==}

law unfit_heard:
  for got: PW.Heard
  for +w: PW.World
  for e: {PP.fit.of(got) == False{} : Bool}
  {PP.hubward.v(PP.decide.fit(got, w)) == False{} : Bool}

def unfit_heard(got, w, e):
  match got:
    case PW.Open{}:
      {==}
    case PW.Heard{a}:
      unfit_answer(a, w, e)

law unfit_kept:
  for k: PP.Kept
  for +w: PW.World
  for e: {PP.fit(w) == False{} : Bool}
  {PP.hubward.v(PP.decide.kept(k, w)) == False{} : Bool}

def unfit_kept(k, w, e):
  match k:
    case PP.Kept{}:
      unfit_heard(PW.heard(w, PW.Judged{}), w, e)
    case PP.Stray{_path}:
      {==}
    case PP.KeptWait{}:
      {==}
    case PP.KeptNo{_why}:
      {==}

law unfit_walk:
  for k: K.Walked
  for +w: PW.World
  for e: {PP.fit(w) == False{} : Bool}
  {PP.hubward.v(PP.decide.walk(k, w)) == False{} : Bool}

def unfit_walk(k, w, e):
  match k:
    case K.Walked{_h, _root, _fs, _sums}:
      unfit_kept(PP.stray(w), w, e)
    case K.Asks{_at}:
      {==}
    case K.Refused{_why}:
      {==}

law unfit_clean:
  for b: Bool
  for +text: String
  for +w: PW.World
  for e: {PP.fit(w) == False{} : Bool}
  {PP.hubward.v(PP.decide.clean(b, text, w)) == False{} : Bool}

def unfit_clean(b, _text, w, e):
  match b:
    case True{}:
      {==}
    case False{}:
      unfit_walk(PP.walked(w), w, e)

law unfit_status:
  for s: PP.Status
  for +w: PW.World
  for e: {PP.fit(w) == False{} : Bool}
  {PP.hubward.v(PP.decide.status(s, w)) == False{} : Bool}

def unfit_status(s, w, e):
  match s:
    case PP.Said{+text}:
      unfit_clean(PP.dirty(text), text, w, e)
    case PP.StatusWait{}:
      {==}
    case PP.StatusNo{_why}:
      {==}

law unfit_led:
  for l: PP.Led
  for +w: PW.World
  for e: {PP.fit(w) == False{} : Bool}
  {PP.hubward.v(PP.decide.led(l, w)) == False{} : Bool}

def unfit_led(l, w, e):
  match l:
    case PP.Led{_e, _nv}:
      unfit_status(PP.status(w), w, e)
    case PP.LedNo{_why}:
      {==}

# LAW: an upload is a question for the hub, so questions with none for the hub
# hold no upload
law no_hub_no_upload:
  for asks: List<&2, PW.Ask>
  for e: {PP.to.hub.any(asks) == False{} : Bool}
  {PP.any.upload(asks) == False{} : Bool}

def no_hub_no_upload(asks, e):
  match asks:
    case []:
      {==}
    case h <> +t:
      match h:
        case PW.ToolAsk{_q}:
          no_hub_no_upload(t, e)
        case PW.Tracked{}:
          no_hub_no_upload(t, e)
        case PW.Lock{}:
          no_hub_no_upload(t, e)
        case PW.Judged{}:
          no_hub_no_upload(t, e)
        case PW.Hub{_url}:
          Eq.bit.absurd2(&2, {PP.any.upload(PW.Hub{_url} <> t) == False{} : Bool}, e)
        case PW.Upload{_entry, _named, _says}:
          Eq.bit.absurd2(&2, {PP.any.upload(PW.Upload{_entry, _named, _says} <> t) == False{} : Bool}, e)

# a verdict short of the hub asks it nothing
def short_asks(v: PP.Verdict, e: {PP.hubward.v(v) == False{} : Bool}) -> {PP.asks.hub.v(v) == False{} : Bool}:
  match v:
    case PP.Go{}:
      {==}
    case PP.Pending{_asks}:
      e
    case PP.Stop{_why}:
      {==}

def short_sends(v: PP.Verdict, e: {PP.hubward.v(v) == False{} : Bool}) -> {PP.sends.v(v) == False{} : Bool}:
  match v:
    case PP.Go{}:
      Eq.bit.absurd2(&2, {PP.sends.v(PP.Go{}) == False{} : Bool}, e)
    case PP.Pending{asks}:
      no_hub_no_upload(asks, e)
    case PP.Stop{_why}:
      {==}

def short_fails(
  v: PP.Verdict,
  +w: PW.World,
  e: {PP.hubward.v(v) == False{} : Bool}
) -> {PP.succeeds.plan(PP.plan.v(v, w)) == False{} : Bool}:
  match v:
    case PP.Go{}:
      Eq.bit.absurd2(&2, {PP.succeeds.plan(PP.plan.v(PP.Go{}, w)) == False{} : Bool}, e)
    case PP.Pending{_asks}:
      {==}
    case PP.Stop{_why}:
      {==}

def Laws.pub_unfit_asks_no_hub(w, e):
  short_asks(PP.decide(w), unfit_led(PP.led(w), w, e))

def Laws.pub_unfit_sends_nothing(w, e):
  short_sends(PP.decide(w), unfit_led(PP.led(w), w, e))

def Laws.pub_unfit_refuses(w, e):
  short_fails(PP.decide(w), w, unfit_led(PP.led(w), w, e))

# `ez doctor` reads the lock's lines from parts it worked out once, which
# laws/DoctorReadsOnce.bend proves are the readings the World would give
def Laws.judged_is_doctors(kw):
  match kw:
    case Kept.World{+cc, +lib, +ledger, +lock, +ks}:
      match lock:
        case Kept.Lock{+text, +locked, +names, +came, +is_locked, +is_names, +is_came}:
          +lk : Kept.Lock = Kept.Lock{text, locked, names, came, is_locked, is_names, is_came}
          +note : DP.Note = DP.lock.note(DP.deps.count(DP.ledger.seen(DW.read.of(ledger))), locked)
          %Equal.sym(DP.Locked, DP.locked.of(text), locked, is_locked)
            : {note <> Kept.fresh.notes(text, ledger, lk, ks)
              == DP.lock.note(DP.deps.count(DP.ledger.seen(DW.read.of(ledger))), _)
                <> DP.checked(Once.dw(cc, lib, ledger, lk, ks)) : List<&2, DP.Note>}
          Equal.cong(List<&2, DP.Note>, List<&2, DP.Note>, ns => note <> ns, Kept.fresh.notes(text, ledger, lk, ks),
            DP.checked(Once.dw(cc, lib, ledger, lk, ks)), Once.fresh_same(text, cc, lib, ledger, lk, ks))

def Laws.unjoined_is_wrong(_book, _found, why, e):
  %Equal.sym(Bool, String.is_empty(why), False{}, e)
    : {DP.wrong(Bool.pick(List<&2, DP.Note>, _, [],
      [DP.Note{True{}, DW.lockfile() ++ ": not checked, since ez lock refuses here: " ++ why}])) == True{} : Bool}
  {==}

def Laws.wrong_lines_are_wrong_notes(ns):
  match ns:
    case []:
      {==}
    case h <> t:
      match h:
        case DP.Note{wrong, _text}:
          match wrong:
            case True{}:
              {==}
            case False{}:
              Laws.wrong_lines_are_wrong_notes(t)
