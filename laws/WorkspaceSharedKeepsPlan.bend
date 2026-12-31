# folding a plan back over a workspace's ledgers changes what it writes to a
# ledger and what it says about one left as it was, and nothing else: every
# other effect is in the folded plan as the plan had it, in the same order.
import Base
import ../src/check/eq.bend as Eq
import ../src/lock/plan.bend as LP
import ../src/lock/world.bend as WW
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
