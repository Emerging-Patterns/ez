# add/gone: the committed tree `ez add` moves off. A vendored dependency's
# package is committed under `.ez/lib`, so an add that replaces its entry
# leaves a tree no entry names. Both planners remove it, the git one
# (add/plan.bend) and the hub one (add/hub.bend), which replaces a git entry
# when `--rename` says so.
import Base
import ../ledger/manifest.bend as M

# the rest of a scan only when this step was not the hit
def any.step(hit: Bool, rest: Unit -> Bool) -> Bool:
  match hit:
    case True{}:
      True{}
    case False{}:
      rest(Unit{})

# whether a dependency names this hash
def holds(ds: List<&2, M.Dep>, +hash: String) -> Bool:
  match ds:
    case []:
      False{}
    case +h <> t:
      any.step(String.eq(M.dep.hash(h), hash), _u => holds(t, hash))

# whether a char may stand in a hash that names a directory under `.ez/lib`
def char.ok(+ch: Char) -> Bool:
  Bool.not(Bool.or(Char.is_eq(ch, '/'), Char.is_eq(ch, '\\')))

def chars.ok(text: String) -> Bool:
  match text:
    case SNil{}:
      True{}
    case SCon{+h, t}:
      +rest = chars.ok(t)
      Bool.and(char.ok(h), rest)

# a hash `rm -rf .ez/lib/<hash>` removes one tree for, as `ez remove` checks
# it: a `0x` name with no path separator in it
def safe(+hash: String) -> Bool:
  Bool.and(String.starts_with(hash, "0x"), chars.ok(hash))

# the committed tree a re-add moves off: the old hash of a vendored entry
# when the hash moved, it is safe to remove, and nothing left names it
def gone(+old: M.Dep, +hash: String, +left: List<&2, M.Dep>) -> List<&2, String>:
  Bool.pick(List<&2, String>,
    Bool.and(M.source.vendor(M.source.dep(old)),
      Bool.and(Bool.not(String.eq(M.dep.hash(old), hash)),
        Bool.and(safe(M.dep.hash(old)), Bool.not(holds(left, M.dep.hash(old)))))),
    [M.dep.hash(old)], [])
