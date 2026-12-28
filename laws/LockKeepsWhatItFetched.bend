# Every package `ez lock` fetches for a lock it writes is laid under BEND_LIB,
# whether it was cloned or the hub served it, so the build that follows
# fetches none of them again.
#
# Before, only a clone was laid. What the hub served was read, locked and
# thrown away, and the next build or `ez fetch` asked the hub for it again.
#
# This guarantee is proved over the plan (`P.plan`), plain or `--upgrade`.
# `D1.fresh.read(w)` is the hash of every package the World's clones and the
# hub answered this lock that passed every check. That each is laid under the
# name its manifest hashes to is laws/LaidTreeNamedByManifest.bend, that a lock
# that refuses lays none is laws/RefusalWritesNothing.bend, and that the next
# lock lays none of them again is laws/LockIdempotent.bend.
import Base
import ../src/lock/plan.bend as P
import ../src/lock/lock.bend as L
import ../src/lock/world.bend as W
import ./defs/FetchedTrees.bend as D1

# whether an effect lays this hash. Law vocabulary: ez never calls it.
def lays(effect: P.Effect, +hash: String) -> Bool:
  match effect:
    case P.Lay{_place, laid, _files}:
      String.eq(laid, hash)
    case _:
      False{}

# whether a list of effects lays it
def laid(es: List<&2, P.Effect>, +hash: String) -> Bool:
  match es:
    case []:
      False{}
    case e <> t:
      +rest = laid(t, hash)
      Bool.or(lays(e, hash), rest)

# LAW: a lock that does not refuse lays every package it fetched that passed
# every check
law lock_lays_what_it_fetched:
  for +w: W.World
  for +hash: String
  for ok: {P.refuses(w) == False{} : Bool}
  for e: {L.seen.holds(D1.fresh.read(w), hash) == True{} : Bool}
  {laid(P.effects(P.plan(w)), hash) == True{} : Bool}
