# the last write a plan makes of the root's ledger
import Base
import ../../src/lock/plan.bend as LP
import ../../src/ws/folded.bend as Fold

# from where the command runs
def root(+run: Fold.Run, es: List<&2, LP.Effect>) -> Fold.Wrote:
  Fold.wrote(es, Fold.seat(run, ""), Fold.seat.own(Fold.here(run, ""), Fold.seat(run, "")), Fold.Wrote{False{}, ""})
