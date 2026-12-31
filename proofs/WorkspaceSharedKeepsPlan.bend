# proofs of laws/WorkspaceSharedKeepsPlan.bend
import Base
import ../src/check/eq.bend as Eq
import ../src/lock/plan.bend as LP
import ../src/lock/world.bend as WW
import ../src/pkg/path.bend as P
import ../src/ws/folded.bend as Fold
import ../laws/defs/Unheld.bend as D
import ../laws/WorkspaceSharedKeepsPlan.bend as Laws

# LAW: a write at a path no listed ledger is written at is the write it was
law passed:
  for fs: List<&2, Fold.Folded>
  for +run: Fold.Run
  for +path: String
  for +text: String
  for +rest: List<&2, LP.Effect>
  for +free: {D.unheld(fs, run, path) == True{} : Bool}
  {Fold.write.in(fs, run, path, text, rest) == LP.Write{path, text} <> rest : List<&2, LP.Effect>}

def passed(fs, run, path, text, rest, free):
  match fs:
    case []:
      {==}
    case Fold.Folded{+dir, +moved, +folded, _why} <> +tl:
      +miss = Eq.not.true(Fold.hit(run, dir, path), Eq.and.left(Bool.not(Fold.hit(run, dir, path)),
        D.unheld(tl, run, path), free))
      %Equal.sym(Bool, Fold.hit(run, dir, path), False{}, miss)
        : {Fold.write.choose(_, Fold.put.one(Bool.or(moved, Fold.here(run, dir)), path, folded, rest),
            Fold.write.in(tl, run, path, text, rest)) == LP.Write{path, text} <> rest : List<&2, LP.Effect>}
      passed(tl, run, path, text, rest,
        Eq.and.right(Bool.not(Fold.hit(run, dir, path)), D.unheld(tl, run, path), free))

def Laws.lay_kept(pl, hash, files, fs, run, tl):
  {==}

def Laws.drop_kept(hash, fs, run, tl):
  {==}

def Laws.name_kept(nv, hash, fs, run, tl):
  {==}

def Laws.line_kept(line, fs, run, tl, no):
  %Equal.sym(Bool, Fold.stale(fs, line), False{}, no)
    : {Fold.say.put(_, line, Fold.fold.effects(tl, fs, run))
        == LP.Say{line} <> Fold.fold.effects(tl, fs, run) : List<&2, LP.Effect>}
  {==}

def Laws.stale_line_dropped(line, fs, run, tl, yes):
  %Equal.sym(Bool, Fold.stale(fs, line), True{}, yes)
    : {Fold.say.put(_, line, Fold.fold.effects(tl, fs, run)) == Fold.fold.effects(tl, fs, run) : List<&2, LP.Effect>}
  {==}

def Laws.every_ledger_left(dir, moved, text, why, tl, line):
  {==}

def Laws.other_write_kept(path, text, fs, run, tl, free):
  passed(fs, run, path, text, Fold.fold.effects(tl, fs, run), free)

def Laws.ledger_write_folded(dir, moved, folded, why, tl, run, path, text, rest):
  {==}

def Laws.every_late_write(dir, moved, text, why, tl, run, es, names):
  {==}

def Laws.late_then_plan(why, fs, run, es, names, outcome):
  {==}

def Laws.lock_lay_kept(pl, hash, files, a, b, heads):
  {==}

def Laws.lock_drop_kept(hash, a, b, heads):
  {==}

def Laws.lock_name_kept(nv, hash, a, b, heads):
  {==}

def Laws.lock_line_said(line, a, b, heads):
  {==}

def Laws.lock_other_write_kept(path, text, a, b, heads, other):
  %Equal.sym(Bool, Bool.or(String.eq(path, a), String.eq(path, b)), False{}, other)
    : {LP.Write{path, Fold.unlisted.text(_, heads, text)} == LP.Write{path, text} : LP.Effect}
  {==}

def Laws.lock_write_stripped(path, text, a, b, heads, lock):
  %Equal.sym(Bool, Bool.or(String.eq(path, a), String.eq(path, b)), True{}, lock)
    : {LP.Write{path, Fold.unlisted.text(_, heads, text)}
      == LP.Write{path, String.join(Fold.lock.skip(String.lines(text), heads, False{}), "\n")} : LP.Effect}
  {==}

def Laws.lock_every_effect(e, tl, a, b, heads):
  {==}

def Laws.lock_is_the_roots(es, at, rel, heads):
  {==}
