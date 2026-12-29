# `ez lock` checks the bytes of a hub package's tree once. The check is what
# says whether the tree under BEND_LIB may answer for the hub
# (laws/LockedHubTreeRead.bend), so it is made as the tree is read, and it
# hashes every file. The planner needs its verdict again to decide the lock,
# and in every round the texts of the package that import a package. Both are
# kept beside the answer (`Heard.Tree`), each with a proof that it is that
# answer's own. The lock being rewritten is parsed once in the same way, for
# the packages it records and for the names (`Heard.Held`, `Heard.Lock`).
#
# So an answer kept this way is the answer `W.laid.hub` gives
# (`kept_tree_answers`), or the lock's text (`kept_lock_answers`), and the
# lock's rounds ask, refuse and write what they would over the answers alone,
# each checked again (`kept_checks_step`), round after round
# (`kept_checks_start`, `kept_checks_grow`). `ez doctor` takes from the lock's
# planner what a World still asks and what is decided on it
# (`kept_checks_ask`, `kept_checks_decide`).
#
# This guarantee is proved over the pure steps. That the interpreter keeps
# what `Heard.laid` gave it is trusted in src/ez/app.bend.
import Base
import ../src/lock/world.bend as W
import ../src/lock/up.bend as Up
import ../src/lock/plan.bend as P
import ../src/lock/heard.bend as H
import ../src/ws/up.bend as U

# the reply a kept answer is. Law vocabulary: ez never calls it.
def kept(got: Maybe<&2, H.Heard>) -> Maybe<&2, W.Reply>:
  match got:
    case None{}:
      None{}
    case Some{heard}:
      Some{H.reply(heard)}

# the reply an answer to a question is. Law vocabulary.
def replied(got: Maybe<&2, W.Answer>, ask: W.Ask) -> Maybe<&2, W.Reply>:
  match got:
    case None{}:
      None{}
    case Some{answer}:
      Some{W.Reply{ask, answer}}

# LAW: a tree read and checked answers for the hub exactly when `W.laid.hub`
# lets it, and with the same answer
law kept_tree_answers:
  for +text: String
  for +hub: String
  for +ask: W.Ask
  for +manifest: String
  for +ss: List<&2, String>
  {kept(H.laid(H.hold(text), hub, ask, manifest, ss))
    == replied(W.laid.hub(text, hub, W.ask.hash(ask), manifest, ss), ask) : Maybe<&2, W.Reply>}

# LAW: the lock read once answers a question with its text
law kept_lock_answers:
  for +text: String
  for +ask: W.Ask
  {H.reply(H.lock(ask, H.hold(text))) == W.Reply{ask, W.Locked{text}} : W.Reply}

# LAW: over answers with their checks kept, the lock takes the step it takes
# over the answers alone, whatever it is asked to lock
law kept_checks_step:
  for back: U.Back
  for hw: H.World
  {U.step.heard(back, hw) == U.step(back, H.world(hw)) : P.Step}

# LAW: the first round starts from the World itself
law kept_checks_start:
  for world: W.World
  {H.world(H.start(world)) == world : W.World}

# LAW: and each round adds the answers it heard, and nothing else
law kept_checks_grow:
  for hw: H.World
  for +hs: List<&2, H.Heard>
  for +us: List<&2, Up.Reply>
  {H.world(H.more(hw, hs, us)) == W.more(H.world(hw), H.replies(hs), us) : W.World}

# LAW: what a World still asks is the same with the checks kept
law kept_checks_ask:
  for hw: H.World
  {H.asked(hw) == P.open(H.world(hw)) : P.Open}

# LAW: and what is decided on it
law kept_checks_decide:
  for hw: H.World
  {H.decided(hw) == P.decided(H.world(hw)) : P.Doc}
