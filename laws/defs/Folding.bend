# what folding a plan back folds the ledgers with
import Base
import ../../src/ledger/manifest.bend as M
import ../../src/ws/workspace.bend as W
import ../../src/ws/folded.bend as Fold

# the entries after the plan, the one the command shares added when new
def after(
  +key: String,
  +bs: List<&2, Fold.Both>,
  +run: Fold.Run,
  +next: List<&2, M.Dep>
) -> List<&2, M.Dep>:
  Fold.add.entry(key, Fold.own.deps(bs, run), Fold.rel.of(run), next)

# every ledger folded with them, kept when none is new or moved
def ledgers(
  +was: List<&2, M.Dep>,
  +key: String,
  +spec: W.Spec,
  +run: Fold.Run,
  +bs: List<&2, Fold.Both>,
  +next: List<&2, M.Dep>
) -> List<&2, Fold.Folded>:
  Fold.fold.all(bs, after(key, bs, run, next), Fold.spec.sharing(spec, after(key, bs, run, next)),
    Bool.and(List.is_empty(&2, String, Fold.names.moved(was, after(key, bs, run, next))),
      List.is_empty(&2, String, Fold.names.new(was, after(key, bs, run, next)))), run, key)
