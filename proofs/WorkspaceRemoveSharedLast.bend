# proofs of laws/WorkspaceRemoveSharedLast.bend
import Base
import ../src/ledger/manifest.bend as M
import ../src/check/str.bend as Str
import ../src/ws/shared.bend as Sh
import ../src/ws/folded.bend as Fold
import ../laws/WorkspaceRemoveSharedLast.bend as Laws
import ../src/lock/plan.bend as LP
import ../src/lock/world.bend as WW
import ../src/lock/book.bend as Book
import ../src/ws/workspace.bend as W
import ../src/ws/up.bend as UUp
import ../laws/defs/RootWrote.bend as D

# the entries without a name, one that has it not among them, by the head
def gone.at(
  hit: Bool,
  +hd: M.Dep,
  +tl: List<&2, M.Dep>,
  +name: String,
  at: {String.eq(M.dep.name(hd), name) == hit : Bool},
  rec: {Sh.has(Fold.entries.without(tl, name), name) == False{} : Bool}
) -> {Sh.has(Bool.pick(List<&2, M.Dep>, hit, Fold.entries.without(tl, name), hd <> Fold.entries.without(tl, name)),
  name) == False{} : Bool}:
  match hit:
    case True{}:
      rec
    case False{}:
      %Equal.sym(Bool, String.eq(M.dep.name(hd), name), False{}, at)
        : {Bool.or(_, Sh.has(Fold.entries.without(tl, name), name)) == False{} : Bool}
      rec

def Laws.remove_alone(_name, _pl):
  {==}

def Laws.remove_unshared(_name, _spec, _book, _fs, _run, _pl):
  {==}

def Laws.refused_remove_kept(_name, _spec, _book, _fs, _run, _es, _outcome):
  {==}

def Laws.taken_entry_stays(_name, _spec, _book, _run, _es, _outcome):
  {==}

def Laws.taken_by_any(_bk, _dir, _wr, _tl, _name):
  {==}

def Laws.entry_gone(ds, name):
  match ds:
    case []:
      {==}
    case +hd <> tl:
      gone.at(String.eq(M.dep.name(hd), name), hd, tl, name, {==}, Laws.entry_gone(tl, name))

def Laws.other_entries_stay(hd, tl, name, other):
  %Equal.sym(Bool, String.eq(M.dep.name(hd), name), False{}, other)
    : {Bool.pick(List<&2, M.Dep>, _, Fold.entries.without(tl, name), hd <> Fold.entries.without(tl, name))
      == hd <> Fold.entries.without(tl, name) : List<&2, M.Dep>}
  {==}

def Laws.root_remove_refused(_users, _name, _spec, _book):
  {==}

def Laws.still_taken_named(name, users):
  {==}

def Laws.every_write_rewritten(e, tl, a, b, text):
  {==}

def Laws.lay_stays(pl, hash, files, a, b, text, rest):
  {==}

def Laws.drop_stays(hash, a, b, text, rest):
  {==}

def Laws.said_stays(line, a, b, text, rest):
  {==}

def Laws.recorded_stays(nv, hash, a, b, text, rest):
  {==}

def Laws.root_write_replaced(path, was, a, b, text, rest):
  {==}

def Laws.root_write_placed(es, a, b, text):
  {==}

def Laws.root_write_added(es, a, b, text):
  {==}

def Laws.table_without_entry(es, ex, sh, name):
  {==}

def Laws.root_text_without_entry(mm, spec, old, text):
  {==}

def Laws.entry_goes_with_the_plan(name, spec, book, run, es, outcome):
  {==}
