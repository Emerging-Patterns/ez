# folding a plan back over a workspace's ledgers changes what it writes to a
# ledger and what it says about one left as it was, and nothing else: every
# other effect is in the folded plan as the plan had it, in the same order.
import Base
import ../src/check/eq.bend as Eq
import ../src/lock/plan.bend as LP
import ../src/lock/world.bend as WW
import ../src/pkg/path.bend as P
import ../src/ws/folded.bend as Fold
import ../laws/defs/Unheld.bend as D

# LAW: a package the plan lays is laid, where the plan had it
law lay_kept:
  for +pl: LP.Place
  for +hash: String
  for +files: List<&2, WW.Source>
  for +fs: List<&2, Fold.Folded>
  for +run: Fold.Run
  for +tl: List<&2, LP.Effect>
  {Fold.fold.effects(LP.Lay{pl, hash, files} <> tl, fs, run)
      == LP.Lay{pl, hash, files} <> Fold.fold.effects(tl, fs, run) : List<&2, LP.Effect>}

# LAW: a package the plan drops is dropped, where the plan had it
law drop_kept:
  for +hash: String
  for +fs: List<&2, Fold.Folded>
  for +run: Fold.Run
  for +tl: List<&2, LP.Effect>
  {Fold.fold.effects(LP.Drop{hash} <> tl, fs, run)
      == LP.Drop{hash} <> Fold.fold.effects(tl, fs, run) : List<&2, LP.Effect>}

# LAW: a name the plan records is recorded, where the plan had it
law name_kept:
  for +nv: String
  for +hash: String
  for +fs: List<&2, Fold.Folded>
  for +run: Fold.Run
  for +tl: List<&2, LP.Effect>
  {Fold.fold.effects(LP.Name{nv, hash} <> tl, fs, run)
      == LP.Name{nv, hash} <> Fold.fold.effects(tl, fs, run) : List<&2, LP.Effect>}

# LAW: a line about no ledger left as it was is said, where the plan had it
law line_kept:
  for +line: String
  for +fs: List<&2, Fold.Folded>
  for +run: Fold.Run
  for +tl: List<&2, LP.Effect>
  for +no: {Fold.stale(fs, line) == False{} : Bool}
  {Fold.fold.effects(LP.Say{line} <> tl, fs, run)
      == LP.Say{line} <> Fold.fold.effects(tl, fs, run) : List<&2, LP.Effect>}

# LAW: and one that says a ledger moved that was left as it was is not
law stale_line_dropped:
  for +line: String
  for +fs: List<&2, Fold.Folded>
  for +run: Fold.Run
  for +tl: List<&2, LP.Effect>
  for +yes: {Fold.stale(fs, line) == True{} : Bool}
  {Fold.fold.effects(LP.Say{line} <> tl, fs, run) == Fold.fold.effects(tl, fs, run) : List<&2, LP.Effect>}

# LAW: every ledger left as it was is looked for in a line
law every_ledger_left:
  for +dir: String
  for +moved: Bool
  for +text: String
  for +why: String
  for +tl: List<&2, Fold.Folded>
  for +line: String
  {Fold.stale(Fold.Folded{dir, moved, text, why} <> tl, line)
    == Bool.or(Bool.and(Bool.not(moved), String.ends_with(line, Fold.said(Fold.led.path(dir)))), Fold.stale(tl, line))
    : Bool}

# LAW: a write of a file that is no listed ledger is made, with its text, where the plan had it
law other_write_kept:
  for +path: String
  for +text: String
  for +fs: List<&2, Fold.Folded>
  for +run: Fold.Run
  for +tl: List<&2, LP.Effect>
  for +free: {D.unheld(fs, run, path) == True{} : Bool}
  {Fold.fold.effects(LP.Write{path, text} <> tl, fs, run) == LP.Write{path, text} <> Fold.fold.effects(tl, fs, run)
    : List<&2, LP.Effect>}

# LAW: a write of a ledger is folded at the first listed ledger of its path
law ledger_write_folded:
  for +dir: String
  for +moved: Bool
  for +folded: String
  for +why: String
  for +tl: List<&2, Fold.Folded>
  for +run: Fold.Run
  for +path: String
  for +text: String
  for +rest: List<&2, LP.Effect>
  {Fold.write.in(Fold.Folded{dir, moved, folded, why} <> tl, run, path, text, rest)
    == Fold.write.choose(Fold.hit(run, dir, path),
      Fold.put.one(Bool.or(moved, Fold.here(run, dir)), path, folded, rest),
      Fold.write.in(tl, run, path, text, rest)) : List<&2, LP.Effect>}

# LAW: a ledger that moved and that the plan writes nowhere is written, whichever it is among them
law every_late_write:
  for +dir: String
  for +moved: Bool
  for +text: String
  for +why: String
  for +tl: List<&2, Fold.Folded>
  for +run: Fold.Run
  for +es: List<&2, LP.Effect>
  for +names: String
  {Fold.late(Fold.Folded{dir, moved, text, why} <> tl, run, es, names)
    == Fold.late.put(Bool.and(moved, Bool.not(Fold.late.written(Fold.wrote(es, Fold.seat(run, dir),
        Fold.seat.own(Fold.here(run, dir), Fold.seat(run, dir)), Fold.Wrote{False{}, ""})))), names, Fold.seat(run,
            dir),
      Fold.led.path(dir), text, Fold.late(tl, run, es, names)) : List<&2, LP.Effect>}

# LAW: and what a folded plan does is those late writes, then the plan's own effects as folded
law late_then_plan:
  for +why: String
  for +fs: List<&2, Fold.Folded>
  for +run: Fold.Run
  for +es: List<&2, LP.Effect>
  for +names: String
  for +outcome: LP.Outcome
  {Fold.fold.plan(True{}, why, fs, run, es, names, outcome)
    == LP.Plan{List.append(&2, LP.Effect, Fold.late(fs, run, es, names), Fold.fold.effects(es, fs, run)), outcome}
    : LP.Plan}

# LAW: and of the lock's write. Taking the tables of unlisted entries out of
# the lock leaves a package laid, dropped or named as it was, and a line said
law lock_lay_kept:
  for +pl: LP.Place
  for +hash: String
  for +files: List<&2, WW.Source>
  for +a: String
  for +b: String
  for +heads: List<&2, String>
  {Fold.unlisted.effect(LP.Lay{pl, hash, files}, a, b, heads) == LP.Lay{pl, hash, files} : LP.Effect}

# LAW: a package dropped
law lock_drop_kept:
  for +hash: String
  for +a: String
  for +b: String
  for +heads: List<&2, String>
  {Fold.unlisted.effect(LP.Drop{hash}, a, b, heads) == LP.Drop{hash} : LP.Effect}

# LAW: a name recorded
law lock_name_kept:
  for +nv: String
  for +hash: String
  for +a: String
  for +b: String
  for +heads: List<&2, String>
  {Fold.unlisted.effect(LP.Name{nv, hash}, a, b, heads) == LP.Name{nv, hash} : LP.Effect}

# LAW: a line said
law lock_line_said:
  for +line: String
  for +a: String
  for +b: String
  for +heads: List<&2, String>
  {Fold.unlisted.effect(LP.Say{line}, a, b, heads) == LP.Say{line} : LP.Effect}

# LAW: a write of another file keeps its text
law lock_other_write_kept:
  for +path: String
  for +text: String
  for +a: String
  for +b: String
  for +heads: List<&2, String>
  for +other: {Bool.or(String.eq(path, a), String.eq(path, b)) == False{} : Bool}
  {Fold.unlisted.effect(LP.Write{path, text}, a, b, heads) == LP.Write{path, text} : LP.Effect}

# LAW: and a write of the lock has the lock's lines without those tables
law lock_write_stripped:
  for +path: String
  for +text: String
  for +a: String
  for +b: String
  for +heads: List<&2, String>
  for +lock: {Bool.or(String.eq(path, a), String.eq(path, b)) == True{} : Bool}
  {Fold.unlisted.effect(LP.Write{path, text}, a, b, heads)
    == LP.Write{path, String.join(Fold.lock.skip(String.lines(text), heads, False{}), "\n")} : LP.Effect}

# LAW: every effect of the plan is looked at so, in its place
law lock_every_effect:
  for +e: LP.Effect
  for +tl: List<&2, LP.Effect>
  for +a: String
  for +b: String
  for +heads: List<&2, String>
  {Fold.unlisted(e <> tl, a, b, heads)
    == Fold.unlisted.effect(e, a, b, heads) <> Fold.unlisted(tl, a, b, heads) : List<&2, LP.Effect>}

# LAW: where the lock is the root's ez.lock.toml, from where the command runs
law lock_is_the_roots:
  for +es: List<&2, LP.Effect>
  for +at: String
  for +rel: String
  for +heads: List<&2, String>
  {Fold.fold.locked(es, Fold.Run{at, rel}, heads)
    == Fold.unlisted(es, P.join(at, "ez.lock.toml"), "ez.lock.toml", heads) : List<&2, LP.Effect>}
