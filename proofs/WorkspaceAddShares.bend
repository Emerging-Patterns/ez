# proofs of laws/WorkspaceAddShares.bend
import Base
import ../src/ledger/manifest.bend as M
import ../src/check/str.bend as Str
import ../src/ws/shared.bend as Sh
import ../src/ws/relock.bend as Rel
import ../src/ws/folded.bend as Fold
import ../laws/WorkspaceAddShares.bend as Laws

def Laws.unflagged_runs(_ws):
  {==}

def Laws.workspace_runs(_root):
  {==}

def Laws.outside_refused(on):
  match on:
    case True{}:
      {==}
    case False{}:
      {==}

def Laws.alone_words_kept(_asked, _near):
  {==}

def Laws.unflagged_shares_nothing(_rename, _hash, _ws):
  {==}

def Laws.other_words_kept(shared, rel, asked, near, miss):
  %Equal.sym(Bool, Fold.names.shared(shared, asked, near), False{}, miss)
    : {Fold.words.pick(_, shared, rel, asked) == asked : Fold.Asked}
  {==}

def Laws.unshared_name_kept(shared, target, ref, entry, rename, near, no):
  %Equal.sym(Bool, Sh.has(shared, target), False{}, no)
    : {Bool.and(Bool.and(_, Bool.not(near)),
      Bool.and(String.is_empty(ref), Bool.and(String.is_empty(entry), String.is_empty(rename)))) == False{} : Bool}
  {==}

def Laws.shared_name_taken(shared, rel, target, yes):
  %Equal.sym(Bool, Sh.has(shared, target), True{}, yes)
    : {Fold.words.pick(Bool.and(Bool.and(_, True{}), True{}), shared, rel, Fold.Asked{target, "", "", ""})
      == Fold.asked.entry(M.find(shared, target), rel) : Fold.Asked}
  {==}

def Laws.hub_entry_asked(name, hash, file, nv, _rel, some):
  %Equal.sym(Bool, String.is_empty(nv), False{}, some)
    : {Fold.Asked{Bool.pick(String, _, hash, nv), "", file, name} == Fold.Asked{nv, "", file, name} : Fold.Asked}
  {==}

def Laws.tagged_entry_asked(name, _hash, file, url, rev, tag, _root, _nar, _vend, rel, some):
  %Equal.sym(Bool, String.is_empty(tag), False{}, some)
    : {Fold.Asked{Fold.target.path(url, rel), Bool.pick(String, _, rev, tag), file, name}
      == Fold.Asked{Fold.target.path(url, rel), tag, file, name} : Fold.Asked}
  {==}

def Laws.new_entry_added(key, ds, dir, next, new):
  %Equal.sym(Bool,
    Bool.and(Bool.not(String.is_empty(key)), Bool.and(Bool.not(Sh.has(next, key)), Sh.has(ds, key))), True{},
    new)
    : {Bool.pick(List<&2, M.Dep>, _,
      List.append(&2, M.Dep, next, [Fold.take(M.Dep{key, "", "", M.Hub{""}}, Fold.key.entry(dir, key, ds))]), next)
      == List.append(&2, M.Dep, next, [Fold.take(M.Dep{key, "", "", M.Hub{""}}, Fold.key.entry(dir, key, ds))])
      : List<&2, M.Dep>}
  {==}

def Laws.nothing_added(_ds, _dir, _next):
  {==}

def Laws.shared_entry_kept(key, ds, dir, next, has):
  %Equal.sym(Bool, Sh.has(next, key), True{}, has)
    : {Bool.pick(List<&2, M.Dep>, Bool.and(Bool.not(String.is_empty(key)), Bool.and(Bool.not(_), Sh.has(ds, key))),
      List.append(&2, M.Dep, next, [Fold.take(M.Dep{key, "", "", M.Hub{""}}, Fold.key.entry(dir, key, ds))]), next)
      == next : List<&2, M.Dep>}
  %Equal.sym(Bool, Bool.and(Bool.not(String.is_empty(key)), False{}), False{},
    Str.and_false(Bool.not(String.is_empty(key))))
    : {Bool.pick(List<&2, M.Dep>, _,
      List.append(&2, M.Dep, next, [Fold.take(M.Dep{key, "", "", M.Hub{""}}, Fold.key.entry(dir, key, ds))]), next)
      == next : List<&2, M.Dep>}
  {==}

def Laws.virtual_root_section(was, shared, hd, _tl, only):
  %Equal.sym(Bool, Fold.only.shares(was, shared, hd), True{}, only)
    : {Bool.pick(List<&2, M.Dep>, _, Fold.fold.drop(was, shared, _tl), hd <> Fold.fold.drop(was, shared, _tl))
      == Fold.fold.drop(was, shared, _tl) : List<&2, M.Dep>}
  {==}

def Laws.virtual_root_keeps(was, shared, hd, tl, other):
  %Equal.sym(Bool, Fold.only.shares(was, shared, hd), False{}, other)
    : {Bool.pick(List<&2, M.Dep>, _, Fold.fold.drop(was, shared, tl), hd <> Fold.fold.drop(was, shared, tl))
      == hd <> Fold.fold.drop(was, shared, tl) : List<&2, M.Dep>}
  {==}

def Laws.packaged_root_keeps(_was, _shared, _mm):
  {==}

def Laws.words_given(_target, _ref, _entry, _rename):
  {==}

# whether a line opens a table or not, with no table to drop it is put
def plain.line(opens: Bool, +line: String) -> {Fold.lock.drops(opens, [], line, False{}) == False{} : Bool}:
  match opens:
    case True{}:
      {==}
    case False{}:
      {==}

def Laws.lock_kept_whole(ls):
  match ls:
    case []:
      {==}
    case +hd <> +tl:
      %Equal.sym(Bool, Fold.lock.drops(String.starts_with(hd, "["), [], hd, False{}), False{},
        plain.line(String.starts_with(hd, "["), hd))
        : {Fold.lock.line(_, hd, Fold.lock.skip(tl, [], _)) == hd <> tl : List<&2, String>}
      %Equal.sym(List<&2, String>, Fold.lock.skip(tl, [], False{}), tl, Laws.lock_kept_whole(tl))
        : {hd <> _ == hd <> tl : List<&2, String>}
      {==}

def Laws.lock_table_dropped(line, tl, heads, dropping, opens, head):
  %Equal.sym(Bool, String.starts_with(line, "["), True{}, opens)
    : {Fold.lock.line(Fold.lock.drops(_, heads, line, dropping), line,
        Fold.lock.skip(tl, heads, Fold.lock.drops(_, heads, line, dropping))) == Fold.lock.skip(tl, heads, True{})
      : List<&2, String>}
  %Equal.sym(Bool, Fold.line.among(heads, line), True{}, head)
    : {Fold.lock.line(_, line, Fold.lock.skip(tl, heads, _)) == Fold.lock.skip(tl, heads, True{})
      : List<&2, String>}
  {==}

def Laws.listed_table_stays(hd, tl, fs, has):
  %Equal.sym(Bool, Fold.listed(fs, M.dep.name(hd)), True{}, has)
    : {Bool.pick(List<&2, String>, _, Fold.unlisted.heads(tl, fs),
      ("[deps." ++ M.dep.name(hd) ++ "]") <> Fold.unlisted.heads(tl, fs)) == Fold.unlisted.heads(tl, fs)
      : List<&2, String>}
  {==}
