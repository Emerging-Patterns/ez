# `ez lock` reads a hub package from its tree under BEND_LIB, and does not ask
# the hub for it, exactly when the lock being rewritten records that hash as a
# package of the hub the ledger names and the tree passes every check the
# hub's own answer has to pass. The answer is then the one the hub would give.
#
# A `0x` name is the digest of what it names, so a tree that passes holds the
# package's bytes wherever it came from. What it does not show is that the hub
# has them. BEND_LIB also holds git packages' trees, and one stays there when
# its dependency moves, while a line may go on importing it. Read as the hub's,
# it would be written into a lock that only the machine holding the tree could
# fetch, where the hub would have refused it (`git_tree_asks_hub`). The lock
# being rewritten is what tells the two apart: it records as the hub's only
# what the hub served when it was made. A lock made against another hub tells
# nothing about this one. This is how uv and cargo take a locked package from
# their caches without asking the registry again.
#
# This guarantee is proved over the choice (`W.laid.hub`), which `H.laid` makes
# for the interpreter (laws/LockChecksTreesOnce.bend). That the interpreter
# puts every tree it finds for a hub package to that choice, and asks the hub
# when there is none or the choice declines it, is trusted in src/ez/app.bend.
import Base
import ../src/toml/toml.bend as T
import ../src/lock/lock.bend as L
import ../src/lock/world.bend as W
import ./defs/LockInputs.bend as D1

# whether one of these packages has this hash and comes from the hub. Law
# vocabulary: ez never calls it.
def holds.hub(ps: List<&2, L.Pack>, +hash: String) -> Bool:
  match ps:
    case []:
      False{}
    case +h <> t:
      +rest = holds.hub(t, hash)
      Bool.or(Bool.and(String.eq(L.pack.hash(h), hash), L.src.served(L.pack.src(h))), rest)

# whether a lock's text records this hash as a package of this hub. Law
# vocabulary.
def recorded(text: String, +hub: String, +hash: String) -> Bool:
  +ss = T.sects(T.parse(text))
  Bool.and(String.eq(L.lock.hub(ss), hub), holds.hub(L.packs(ss), hash))

# LAW: a tree under BEND_LIB answers for a hub package exactly when the lock
# being rewritten records its hash as a package of that hub and its bytes pass
# the checks the hub's answer is put to, and the answer is that one
law laid_answers_for_hub:
  for +text: String
  for +hub: String
  for +hash: String
  for +manifest: String
  for +ss: List<&2, String>
  {W.laid.hub(text, hub, hash, manifest, ss)
    == Bool.pick(Maybe<&2, W.Answer>,
      Bool.and(recorded(text, hub, hash),
        D1.passed(W.accept.src(L.Hub{}, W.Served{False{}}, hash, manifest, ss))),
      Some{W.Got{W.Served{True{}}, manifest, ss}}, None{}) : Maybe<&2, W.Answer>}

# LAW: so the tree of a package the lock records as git's never answers for
# the hub, whatever bytes it holds
law git_tree_asks_hub:
  for +text: String
  for +hub: String
  for +hash: String
  for +manifest: String
  for +ss: List<&2, String>
  for git: {L.src.served(L.pack.src(L.pack_of(T.sects(T.parse(text)), hash))) == False{} : Bool}
  {W.laid.hub(text, hub, hash, manifest, ss) == None{} : Maybe<&2, W.Answer>}
