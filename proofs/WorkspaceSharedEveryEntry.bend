# proofs of laws/WorkspaceSharedEveryEntry.bend
import Base
import ../src/ledger/manifest.bend as M
import ../src/ws/shared.bend as Sh
import ../src/ws/workspace.bend as W
import ../src/toml/toml.bend as T
import emerging-eztoml@0.11.0.0/main.bend as E
import ../src/ws/up.bend as UUp
import ../laws/WorkspaceSharedEveryEntry.bend as Laws

def Laws.had_first_or_rest(d, tl, name):
  {==}

def Laws.every_entry_filled(d, tl, recs):
  {==}

def Laws.every_entry_judged(d, tl):
  {==}

def Laws.every_entry_written(d, tl):
  {==}

def Laws.every_section_read(name, path, rows, tl):
  {==}

def Laws.deps_table_read(val, tl):
  {==}

def Laws.other_key_passed(name, val, tl, no):
  %Equal.sym(Bool, String.eq(name, "deps"), False{}, no)
    : {W.shared.at(_, val, W.shared.rows(tl)) == W.shared.rows(tl) : List<&2, M.Dep>}
  {==}

def Laws.value_entry_refused(name, text, tl, said):
  %Equal.sym(Bool, String.is_empty(text), False{}, said)
    : {String.append("ez: [workspace.deps] ", String.append(name, String.append(
        " is not a section; write a [workspace.deps.", String.append(name, String.append(
          "] section with hub = \"", String.append(Bool.pick(String, _, String.append(name, "@<version>"), text),
            "\" under it"))))))
      == String.append("ez: [workspace.deps] ", String.append(name, String.append(
        " is not a section; write a [workspace.deps.", String.append(name, String.append(
          "] section with hub = \"", String.append(text, "\" under it")))))) : String}
  {==}

def Laws.deps_not_table_refused(text):
  {==}

def Laws.section_entry_passed(name, path, rows, tl):
  {==}

def Laws.deps_judged(val, tl):
  {==}

def Laws.other_key_not_judged(name, val, tl, no):
  %Equal.sym(Bool, String.eq(name, "deps"), False{}, no)
    : {W.shared.at.why(_, val, W.shared.why(tl)) == W.shared.why(tl) : String}
  {==}

def Laws.unreadable_table_refused(rows, no):
  %Equal.sym(Bool, String.is_empty(W.shared.why(rows)), False{}, no)
    : {W.table.shared(_, W.shared.why(rows), rows) == W.Bad{W.shared.why(rows)} : W.Read}
  {==}

def Laws.entry_name_refused(name, src, hash, entry):
  {==}

def Laws.entry_name_asked(name, hash, file, src):
  {==}

def Laws.every_entry_moved(d, tl, recs, js):
  {==}

def Laws.entry_takes_pin(d, tl, recs, js, held):
  %Equal.sym(Bool, Sh.has(js, M.dep.name(Sh.fill.one(d, recs))), True{}, held)
    : {UUp.shared.ask(d, Sh.fill.one(d, recs), Bool.pick(M.Dep, _, UUp.dep.back(Sh.fill.one(d, recs), js),
        Sh.fill.one(d, recs))) <> UUp.shared.moved.all(tl, recs, js)
      == UUp.shared.ask(d, Sh.fill.one(d, recs), UUp.dep.back(Sh.fill.one(d, recs), js))
        <> UUp.shared.moved.all(tl, recs, js) : List<&2, M.Dep>}
  {==}

def Laws.entry_keeps_pin(d, tl, recs, js, miss):
  %Equal.sym(Bool, Sh.has(js, M.dep.name(Sh.fill.one(d, recs))), False{}, miss)
    : {UUp.shared.ask(d, Sh.fill.one(d, recs), Bool.pick(M.Dep, _, UUp.dep.back(Sh.fill.one(d, recs), js),
        Sh.fill.one(d, recs))) <> UUp.shared.moved.all(tl, recs, js)
      == UUp.shared.ask(d, Sh.fill.one(d, recs), Sh.fill.one(d, recs)) <> UUp.shared.moved.all(tl, recs, js)
      : List<&2, M.Dep>}
  {==}
