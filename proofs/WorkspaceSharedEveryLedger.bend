# proofs of laws/WorkspaceSharedEveryLedger.bend
import Base
import ../src/ledger/manifest.bend as M
import ../src/ledger/render.bend as Rend
import ../src/ws/shared.bend as Sh
import ../src/ws/workspace.bend as W
import ../src/ws/joint.bend as J
import ../src/ws/folded.bend as Fold
import ../src/lock/book.bend as Book
import ../src/lock/plan.bend as LP
import ../src/ws/doctor.bend as Doc
import ../src/doctor/plan.bend as DP
import ../laws/WorkspaceSharedEveryLedger.bend as Laws

def Laws.every_member_ledger(at, book, tl, dirs):
  {==}

def Laws.every_ledger_written_out(at, book, tl, shared, dirs):
  {==}

def Laws.every_member_joined(dir, mm, tl, shared):
  {==}

def Laws.every_declaration_said(at, d, tl):
  {==}

def Laws.every_member_said(dir, name, entry, bin, hub, pubas, pubver, ds, ts, tl):
  {==}

def Laws.first_declarer_looked_for(at, d, tl, name, no):
  %Equal.sym(Bool, String.eq(M.dep.name(d), name), False{}, no)
    : {Sh.first(Bool.pick(String, _, at, ""), J.said.first(tl, name)) == J.said.first(tl, name) : String}
  {==}

def Laws.later_declaration_compared(at, d, tl, all, ok):
  %Equal.sym(Bool, J.dep.eq(d, M.find(all, M.dep.name(d))), True{}, ok)
    : {Sh.first(Bool.pick(String, _, "", String.append(at, String.append(" asks for ", Sh.version(d)))),
        J.said.odd(tl, all)) == J.said.odd(tl, all) : String}
  {==}

def Laws.every_section_looked_at(d, tl, name):
  {==}

def Laws.taker_listed(dir, mm, tl, name, yes):
  %Equal.sym(Bool, J.takes(J.deps.of(mm), name), True{}, yes)
    : {Bool.pick(List<&2, String>, _, J.ledger.at(dir) <> J.users(tl, name), J.users(tl, name))
      == J.ledger.at(dir) <> J.users(tl, name) : List<&2, String>}
  {==}

def Laws.other_member_passed(dir, mm, tl, name, no):
  %Equal.sym(Bool, J.takes(J.deps.of(mm), name), False{}, no)
    : {Bool.pick(List<&2, String>, _, J.ledger.at(dir) <> J.users(tl, name), J.users(tl, name))
      == J.users(tl, name) : List<&2, String>}
  {==}

def Laws.every_section_folded(was, shared, dir, own, key, d, tl):
  {==}

def Laws.every_section_judged(d, tl, shared, dir, no):
  %Equal.sym(Bool, Sh.has(shared, M.dep.name(d)), False{}, no)
    : {Sh.first(Bool.pick(String, Bool.and(_, Bool.and(Bool.not(Sh.bare(d)),
          Fold.differs(J.dep.at(dir, d), J.dep.at("", M.find(shared, M.dep.name(d)))))),
        J.shared.odd.why(Fold.led.path(dir), J.dep.at(dir, d), J.dep.at("", M.find(shared, M.dep.name(d)))), ""),
      Fold.odd(tl, shared, dir)) == Fold.odd(tl, shared, dir) : String}
  {==}

def Laws.every_ledger_judged(dir, moved, text, here, tl):
  {==}

def Laws.every_ledger_folded(b, tl, shared, spec, kept, run, key):
  {==}

def Laws.every_ledger_beside(run, led, tl, es):
  {==}

def Laws.last_write_wins(e, tl, a, b, was):
  {==}

def Laws.every_entry_after(d, tl, run, bs):
  {==}

def Laws.every_section_read_for_entry(dir, book, wr, tl, run, own, entry):
  {==}

def Laws.moved_entry_named(d, tl, now, off):
  %Equal.sym(Bool, String.eq(Rend.dep(d), Rend.dep(M.find(now, M.dep.name(d)))), False{}, off)
    : {Bool.pick(List<&2, String>, _, Fold.names.moved(tl, now), M.dep.name(d) <> Fold.names.moved(tl, now))
      == M.dep.name(d) <> Fold.names.moved(tl, now) : List<&2, String>}
  {==}

def Laws.kept_entry_not_named(d, tl, now, same):
  %Equal.sym(Bool, String.eq(Rend.dep(d), Rend.dep(M.find(now, M.dep.name(d)))), True{}, same)
    : {Bool.pick(List<&2, String>, _, Fold.names.moved(tl, now), M.dep.name(d) <> Fold.names.moved(tl, now))
      == Fold.names.moved(tl, now) : List<&2, String>}
  {==}

def Laws.every_unused_noted(name, tl):
  {==}

def Laws.new_entry_named(was, d, tl, new):
  %Equal.sym(Bool, Sh.has(was, M.dep.name(d)), False{}, new)
    : {Bool.pick(List<&2, String>, _, Fold.names.new(was, tl), M.dep.name(d) <> Fold.names.new(was, tl))
      == M.dep.name(d) <> Fold.names.new(was, tl) : List<&2, String>}
  {==}

def Laws.old_entry_not_named(was, d, tl, old):
  %Equal.sym(Bool, Sh.has(was, M.dep.name(d)), True{}, old)
    : {Bool.pick(List<&2, String>, _, Fold.names.new(was, tl), M.dep.name(d) <> Fold.names.new(was, tl))
      == Fold.names.new(was, tl) : List<&2, String>}
  {==}

def Laws.own_ledger_looked_for(dir, book, wr, tl, run):
  {==}

def Laws.recorded_key_looked_for(d, tl, recs, hash):
  {==}

def Laws.every_line_compared(head, tl, line):
  {==}

def Laws.every_ledger_asked(dir, moved, text, why, tl, name):
  {==}
