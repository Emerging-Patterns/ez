# proofs of laws/LockedHubTreeRead.bend
import Base
import ../src/toml/toml.bend as T
import ../src/check/str.bend as Str
import ../src/lock/lock.bend as L
import ../src/lock/world.bend as W
import ../laws/LockedHubTreeRead.bend as Laws
import ../laws/defs/LockInputs.bend as D1

# whether the package a lock records under a hash comes from the hub
def served.at(+ss: List<&2, T.Sect>, +key: String) -> Bool:
  L.src.served(L.pack.src(L.pack_of(ss, key)))

# LAW: a bit takes in an `and` that holds it
law absorbs:
  for +a: Bool
  for b: Bool
  {Bool.or(a, Bool.and(b, a)) == a : Bool}

def absorbs(a, b):
  match a b:
    case True{} _:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}

# LAW: one hash more in front of the ones looked through, once it was asked
# whether it is the one wanted
law holds.step:
  for b: Bool
  for +ss: List<&2, T.Sect>
  for +hd: String
  for +key: String
  for +rest: Bool
  for e: {String.eq(hd, key) == b : Bool}
  {Bool.or(Bool.and(b, served.at(ss, hd)), Bool.and(rest, served.at(ss, key)))
    == Bool.and(L.any.step(b, _u => rest), served.at(ss, key)) : Bool}

def holds.step(b, ss, hd, key, rest, e):
  match b:
    case True{}:
      %Str.string_eq_true(hd, key, e)
        : {Bool.or(served.at(ss, hd), Bool.and(rest, served.at(ss, _)))
          == served.at(ss, _) : Bool}
      absorbs(served.at(ss, hd), rest)
    case False{}:
      {==}

# LAW: the packages under a list of hashes hold one from the hub exactly when
# the hash is listed and the lock records it as the hub's
law holds.packs:
  for +ss: List<&2, T.Sect>
  for hs: List<&2, String>
  for +key: String
  {Laws.holds.hub(L.packs.at(ss, hs), key)
    == Bool.and(L.seen.holds(hs, key), served.at(ss, key)) : Bool}

def holds.packs(ss, hs, key):
  match hs:
    case []:
      {==}
    case +h <> +t:
      Equal.trans(Bool,
        Bool.or(Bool.and(String.eq(h, key), served.at(ss, h)), Laws.holds.hub(L.packs.at(ss, t), key)),
        Bool.or(Bool.and(String.eq(h, key), served.at(ss, h)),
          Bool.and(L.seen.holds(t, key), served.at(ss, key))),
        Bool.and(L.any.step(String.eq(h, key), _u => L.seen.holds(t, key)), served.at(ss, key)),
        Equal.cong(Bool, Bool, r => Bool.or(Bool.and(String.eq(h, key), served.at(ss, h)), r),
          Laws.holds.hub(L.packs.at(ss, t), key),
          Bool.and(L.seen.holds(t, key), served.at(ss, key)),
          holds.packs(ss, t, key)),
        holds.step(String.eq(h, key), ss, h, key, L.seen.holds(t, key), {==}))

# LAW: a judged tree answers when it passed
law judged.answers:
  for v: W.Verdict
  for +manifest: String
  for +ss: List<&2, String>
  {W.laid.judged(v, manifest, ss) == Bool.pick(Maybe<&2, W.Answer>, D1.passed(v),
    Some{W.Got{W.Served{True{}}, manifest, ss}}, None{}) : Maybe<&2, W.Answer>}

def judged.answers(v, _manifest, _ss):
  match v:
    case W.Ok{_fs, _srcs}:
      {==}
    case W.No{_why}:
      {==}
    case W.Named{_names}:
      {==}

# LAW: a tree answers when its hash is recorded and it passed
law recorded.answers:
  for b: Bool
  for +hash: String
  for +manifest: String
  for +ss: List<&2, String>
  {W.laid.recorded(b, hash, manifest, ss) == Bool.pick(Maybe<&2, W.Answer>,
    Bool.and(b, D1.passed(W.body(hash, manifest, ss))),
    Some{W.Got{W.Served{True{}}, manifest, ss}}, None{}) : Maybe<&2, W.Answer>}

def recorded.answers(b, hash, manifest, ss):
  match b:
    case True{}:
      judged.answers(W.body(hash, manifest, ss), manifest, ss)
    case False{}:
      {==}

def Laws.laid_answers_for_hub(text, hub, hash, manifest, ss):
  +sects = T.sects(T.parse(text))
  %Equal.sym(Bool, Laws.holds.hub(L.packs(sects), hash),
      Bool.and(L.seen.holds(L.hashes(sects), hash), served.at(sects, hash)),
      holds.packs(sects, L.hashes(sects), hash))
    : {W.laid.hub(text, hub, hash, manifest, ss) == Bool.pick(Maybe<&2, W.Answer>,
      Bool.and(Bool.and(String.eq(L.lock.hub(sects), hub), _),
        D1.passed(W.accept.src(L.Hub{}, W.Served{False{}}, hash, manifest, ss))),
      Some{W.Got{W.Served{True{}}, manifest, ss}}, None{}) : Maybe<&2, W.Answer>}
  recorded.answers(L.records.hub(sects, hub, hash), hash, manifest, ss)

def Laws.git_tree_asks_hub(text, hub, hash, manifest, ss, git):
  +sects = T.sects(T.parse(text))
  %Equal.sym(Bool, served.at(sects, hash), False{}, git)
    : {W.laid.recorded(Bool.and(String.eq(L.lock.hub(sects), hub),
        Bool.and(L.seen.holds(L.hashes(sects), hash), _)), hash, manifest, ss) == None{}
      : Maybe<&2, W.Answer>}
  %Equal.sym(Bool, Bool.and(L.seen.holds(L.hashes(sects), hash), False{}), False{},
      Str.and_false(L.seen.holds(L.hashes(sects), hash)))
    : {W.laid.recorded(Bool.and(String.eq(L.lock.hub(sects), hub), _), hash, manifest, ss)
      == None{} : Maybe<&2, W.Answer>}
  %Equal.sym(Bool, Bool.and(String.eq(L.lock.hub(sects), hub), False{}), False{},
      Str.and_false(String.eq(L.lock.hub(sects), hub)))
    : {W.laid.recorded(_, hash, manifest, ss) == None{} : Maybe<&2, W.Answer>}
  {==}
