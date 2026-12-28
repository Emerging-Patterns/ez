# share/pin: a plain `ez lock` refuses a `[tools.*]` pin it would have to fill.
# It copies every pin as the ledger it is made from has it. A tool's tag or
# commit was resolved by then (lock/open.bend), so what is left with no commit
# or no NAR hash is a tool that asks for neither, and it stops the lock, naming
# the upgrade that picks one. Moving a pin is `ez lock --upgrade`'s, in
# lock/up.bend. A tool pinned by its hub name has nothing to fill: the name
# is the pin, and the lock resolves it as it does an import's.
import Base
import ../ledger/manifest.bend as M

# why a plain lock cannot copy a git pin as it stands, or "" when it can. The
# lock copies `rev` and `narHash` out of the ledger, so a pin missing either is
# refused rather than filled, and the upgrade that fills it is named.
def gap.git(no_rev: Bool, no_nar: Bool, +name: String) -> String:
  match no_rev:
    case True{}:
      "ez: tools." ++ name ++ " has no rev; run `ez lock --upgrade --package " ++
        name ++ "` to pin it"
    case False{}:
      match no_nar:
        case True{}:
          "ez: tools." ++ name ++ " has no narHash; run `ez lock --upgrade --package " ++
            name ++ "` to pin it"
        case False{}:
          ""

# why a tool that is in no git repo cannot be locked, or "" when a hub name
# pins it
def gap.hub(+nv: String, +name: String) -> String:
  Bool.pick(String, String.is_empty(nv), "ez: tools." ++ name ++ " names no hub and no git", "")

# why a plain lock cannot copy a pin as it stands, or "" when it can. A pin
# with no hub name and no repo has nothing to pin, under a plain lock or an
# upgrade.
def gap(pin: M.Cli) -> String:
  M.Cli{n, _e, _b, s} = pin
  match s:
    case M.Hub{named}:
      gap.hub(named, n)
    case M.Git{_url, rev, _tag, _root, nar, _vend}:
      gap.git(String.is_empty(rev), String.is_empty(nar), n)
    case M.Member{_path, _named}:
      "ez: tools." ++ n ++ " has no git"

# this pin's gap when it has one, otherwise the rest's. The rest arrives as a
# thunk and only the arm that wants it applies it, so the first gap stops the
# scan.
def gaps.step(none: Bool, here: String, rest: Unit -> String) -> String:
  match none:
    case True{}:
      rest(Unit{})
    case False{}:
      here

# the first pin, in ledger order, a plain lock cannot copy, or "" when it can
# copy every one
def gaps(ts: List<&2, M.Cli>) -> String:
  match ts:
    case []:
      ""
    case h <> t:
      +here = gap(h)
      gaps.step(String.is_empty(here), here, _u => gaps(t))
