# texts that hash to the sums their files are recorded with
import Base
import ../../src/check/eq.bend as Eq
import ../../src/check/str.bend as Str
import ../../src/pkg/pkg.bend as K
import ../../src/lock/world.bend as W
import ../../src/share/sha.bend as Sha

# LAW: when every text hashes to its file's sum, the files are the texts
# weighed: hashing them again gives the same list
law weighed_again:
  for fs: List<&2, K.Item>
  for ss: List<&2, String>
  for +e: {W.sums.ok(fs, ss) == True{} : Bool}
  {W.weighs(W.laid(fs, ss)) == fs : List<&2, K.Item>}

def weighed_again(fs, ss, e):
  match fs:
    case []:
      match ss:
        case []:
          {==}
        case _s <> _t:
          Eq.bit.absurd(&2, {W.weighs(W.laid([], _s <> _t)) == [] : List<&2, K.Item>}, e)
    case K.Item{+at, +sum} <> +g:
      match ss:
        case []:
          Eq.bit.absurd(&2, {W.weighs(W.laid(K.Item{at, sum} <> g, [])) == K.Item{at, sum} <> g : List<&2, K.Item>}, e)
        case +s <> +t:
          +ok = String.eq(Sha.hex(s), sum)
          %Str.string_eq_true(Sha.hex(s), sum, Eq.and.left(ok, W.sums.ok(g, t), e))
            : {K.Item{at, Sha.hex(s)} <> W.weighs(W.laid(g, t)) == K.Item{at, _} <> g : List<&2, K.Item>}
          Equal.cong(List<&2, K.Item>, List<&2, K.Item>, xs => K.Item{at, Sha.hex(s)} <> xs,
            W.weighs(W.laid(g, t)), g, weighed_again(g, t, Eq.and.right(ok, W.sums.ok(g, t), e)))
