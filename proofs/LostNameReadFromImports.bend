# proofs of laws/LostNameReadFromImports.bend
import Base
import ../src/pkg/pkg.bend as K
import ../src/lock/lock.bend as L
import ../src/lock/plan.bend as P
import ../src/lock/world.bend as W
import ../src/lock/up.bend as Up
import ../src/lock/open.bend as Open
import ../laws/LostNameReadFromImports.bend as Laws

# the two older names, in the order they are looked for
def older(+fs: List<&2, K.Item>) -> List<&2, String>:
  [Laws.readmeless(fs), Laws.bare(fs)]

def Laws.todays_name_kept(hash, fs, used, today):
  %Equal.sym(Bool, L.seen.holds(used, hash), True{}, today)
    : {Open.git.name.step(_, hash, _u => Open.git.name.go(older(fs), hash, used)) == hash : String}
  {==}

def Laws.readmeless_name_kept(hash, fs, used, today, older):
  +want = Laws.readmeless(fs)
  %Equal.sym(Bool, L.seen.holds(used, hash), False{}, today)
    : {Open.git.name.step(_, hash, _u => Open.git.name.go([want, Laws.bare(fs)], hash, used)) == want : String}
  %Equal.sym(Bool, L.seen.holds(used, want), True{}, older)
    : {Open.git.name.step(_, want, _u => Open.git.name.go([Laws.bare(fs)], hash, used)) == want : String}
  {==}

def Laws.bare_name_kept(hash, fs, used, today, older, oldest):
  +mid = Laws.readmeless(fs)
  +want = Laws.bare(fs)
  %Equal.sym(Bool, L.seen.holds(used, hash), False{}, today)
    : {Open.git.name.step(_, hash, _u => Open.git.name.go([mid, want], hash, used)) == want : String}
  %Equal.sym(Bool, L.seen.holds(used, mid), False{}, older)
    : {Open.git.name.step(_, mid, _u => Open.git.name.go([want], hash, used)) == want : String}
  %Equal.sym(Bool, L.seen.holds(used, want), True{}, oldest)
    : {Open.git.name.step(_, want, _u => hash) == want : String}
  {==}

def Laws.unimported_takes_todays(hash, fs, used, today, older, oldest):
  +mid = Laws.readmeless(fs)
  +last = Laws.bare(fs)
  %Equal.sym(Bool, L.seen.holds(used, hash), False{}, today)
    : {Open.git.name.step(_, hash, _u => Open.git.name.go([mid, last], hash, used)) == hash : String}
  %Equal.sym(Bool, L.seen.holds(used, mid), False{}, older)
    : {Open.git.name.step(_, mid, _u => Open.git.name.go([last], hash, used)) == hash : String}
  %Equal.sym(Bool, L.seen.holds(used, last), False{}, oldest)
    : {Open.git.name.step(_, last, _u => hash) == hash : String}
  {==}

def Laws.imports_are_roots(fs):
  match fs:
    case []:
      {==}
    case W.Source{+at, +text} <> +t:
      Equal.cong(List<&2, String>, List<&2, String>,
        k => List.append(&2, String, P.roots.one(W.Source{at, text}), k),
        Open.imported(Laws.found(t)), P.roots(t), Laws.imports_are_roots(t))
