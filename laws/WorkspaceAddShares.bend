# `ez add --workspace` shares a dependency, and `ez add` of one a workspace
# already shares takes it.
#
# `--workspace` is refused outside a workspace, and nowhere else. Given in a
# workspace, the name the add recorded its package under (`--rename`, or the
# section of the command's own ledger that holds the package) is added to the
# entries the root's ledger shares, unless it is shared already. A root that
# has no package gets no section of its own for a shared name.
#
# Where the words are a shared name and nothing else, in a package with
# nothing by that name on disk, the add is of the shared entry: its hub
# package at its version, or its repository at its tag or commit, so no newer
# version is asked for. Any word more and the words are kept as given.
#
# The lock a command writes records no shared entry that no ledger has a
# section for, such as one shared from a root with no package.
#
# Proved here: each of those decisions. Not proved: that the interpreter asks
# them in this order (add/run.bend), and that the entry read from the root's
# text is the one in it (the parser is eztoml's).
import Base
import ../src/ledger/manifest.bend as M
import ../src/add/world.bend as A
import ../src/ws/shared.bend as Sh
import ../src/ws/relock.bend as Rel
import ../src/ws/folded.bend as Fold

# LAW: without the flag nothing is refused for where it runs
law unflagged_runs:
  for +ws: Rel.Ws
  {Fold.outside(False{}, ws) == "" : String}

# LAW: with it, in a workspace, neither
law workspace_runs:
  for +root: Rel.Rooted
  {Fold.outside(True{}, Rel.Inside{root}) == "" : String}

# LAW: and outside one the flag is what is refused
law outside_refused:
  for +on: Bool
  {String.is_empty(Fold.outside(on, Rel.Own{})) == Bool.not(on) : Bool}

# LAW: a command in a project of its own goes on with its words as given
law alone_words_kept:
  for +asked: Fold.Asked
  for +near: Bool
  {Fold.words(Rel.Own{}, asked, near) == asked : Fold.Asked}

# LAW: and without the flag the fold is told nothing of sharing
law unflagged_shares_nothing:
  for +rename: String
  for +hash: String
  for +ws: Rel.Ws
  {Fold.share(Fold.Flag{False{}, rename}, hash, ws) == Fold.No{} : Fold.Share}

# LAW: words with a ref, an entry file or a `--rename` are kept as given, and
# so are words naming something on disk or a name that is not shared
law other_words_kept:
  for +shared: List<&2, M.Dep>
  for +rel: String
  for +asked: Fold.Asked
  for +near: Bool
  for miss: {Fold.names.shared(shared, asked, near) == False{} : Bool}
  {Fold.words.pick(Fold.names.shared(shared, asked, near), shared, rel, asked) == asked : Fold.Asked}

# LAW: a name the workspace does not share is one of those
law unshared_name_kept:
  for +shared: List<&2, M.Dep>
  for +target: String
  for +ref: String
  for +entry: String
  for +rename: String
  for +near: Bool
  for no: {Sh.has(shared, target) == False{} : Bool}
  {Fold.names.shared(shared, Fold.Asked{target, ref, entry, rename}, near) == False{} : Bool}

# LAW: a shared name alone is the add of its entry
law shared_name_taken:
  for +shared: List<&2, M.Dep>
  for +rel: String
  for +target: String
  for yes: {Sh.has(shared, target) == True{} : Bool}
  {Fold.words.pick(Fold.names.shared(shared, Fold.Asked{target, "", "", ""}, False{}), shared, rel,
    Fold.Asked{target, "", "", ""}) == Fold.asked.entry(M.find(shared, target), rel) : Fold.Asked}

# LAW: the planner is given those words
law words_given:
  for +target: String
  for +ref: String
  for +entry: String
  for +rename: String
  {Fold.args(Fold.Asked{target, ref, entry, rename}) == A.Args{target, ref, entry, rename, ""} : A.Args}

# LAW: a hub entry asks for its package at its version, under its name
law hub_entry_asked:
  for +name: String
  for +hash: String
  for +file: String
  for +nv: String
  for +rel: String
  for some: {String.is_empty(nv) == False{} : Bool}
  {Fold.asked.entry(M.Dep{name, hash, file, M.Hub{nv}}, rel) == Fold.Asked{nv, "", file, name} : Fold.Asked}

# LAW: a git entry asks for its repository at its tag when it has one
law tagged_entry_asked:
  for +name: String
  for +hash: String
  for +file: String
  for +url: String
  for +rev: String
  for +tag: String
  for +root: String
  for +nar: String
  for +vend: Bool
  for +rel: String
  for some: {String.is_empty(tag) == False{} : Bool}
  {Fold.asked.entry(M.Dep{name, hash, file, M.Git{url, rev, tag, root, nar, vend}}, rel)
    == Fold.Asked{Fold.target.path(url, rel), tag, file, name} : Fold.Asked}

# LAW: the name the command shares is added when the workspace does not share
# it and the command's ledger has a section for it
law new_entry_added:
  for +key: String
  for +ds: List<&2, M.Dep>
  for +dir: String
  for +next: List<&2, M.Dep>
  for new: {Bool.and(Bool.not(String.is_empty(key)), Bool.and(Bool.not(Sh.has(next, key)), Sh.has(ds, key)))
    == True{} : Bool}
  {Fold.add.entry(key, ds, dir, next)
    == List.append(&2, M.Dep, next, [Fold.take(M.Dep{key, "", "", M.Hub{""}}, Fold.key.entry(dir, key, ds))])
    : List<&2, M.Dep>}

# LAW: a command that shares nothing adds no entry
law nothing_added:
  for +ds: List<&2, M.Dep>
  for +dir: String
  for +next: List<&2, M.Dep>
  {Fold.add.entry("", ds, dir, next) == next : List<&2, M.Dep>}

# LAW: nor does one of a name already shared
law shared_entry_kept:
  for +key: String
  for +ds: List<&2, M.Dep>
  for +dir: String
  for +next: List<&2, M.Dep>
  for has: {Sh.has(next, key) == True{} : Bool}
  {Fold.add.entry(key, ds, dir, next) == next : List<&2, M.Dep>}

# LAW: a root with no package drops the section the command gave it for a
# shared name
law virtual_root_section:
  for +was: List<&2, M.Dep>
  for +shared: List<&2, M.Dep>
  for +hd: M.Dep
  for +tl: List<&2, M.Dep>
  for only: {Fold.only.shares(was, shared, hd) == True{} : Bool}
  {Fold.fold.drop(was, shared, hd <> tl) == Fold.fold.drop(was, shared, tl) : List<&2, M.Dep>}

# LAW: and keeps every other
law virtual_root_keeps:
  for +was: List<&2, M.Dep>
  for +shared: List<&2, M.Dep>
  for +hd: M.Dep
  for +tl: List<&2, M.Dep>
  for other: {Fold.only.shares(was, shared, hd) == False{} : Bool}
  {Fold.fold.drop(was, shared, hd <> tl) == hd <> Fold.fold.drop(was, shared, tl) : List<&2, M.Dep>}

# LAW: a root with a package loses none
law packaged_root_keeps:
  for +was: List<&2, M.Dep>
  for +shared: List<&2, M.Dep>
  for +mm: M.Manifest
  {Fold.fold.virtual(False{}, was, shared, mm) == mm : M.Manifest}

# LAW: a lock with no table to drop is left as it is
law lock_kept_whole:
  for +ls: List<&2, String>
  {Fold.lock.skip(ls, [], False{}) == ls : List<&2, String>}

# LAW: the line that opens a dropped table goes, and what follows is in it
law lock_table_dropped:
  for +line: String
  for +tl: List<&2, String>
  for +heads: List<&2, String>
  for +dropping: Bool
  for opens: {String.starts_with(line, "[") == True{} : Bool}
  for head: {Fold.line.among(heads, line) == True{} : Bool}
  {Fold.lock.skip(line <> tl, heads, dropping) == Fold.lock.skip(tl, heads, True{}) : List<&2, String>}

# LAW: a shared name some ledger has a section for keeps its table
law listed_table_stays:
  for +hd: M.Dep
  for +tl: List<&2, M.Dep>
  for +fs: List<&2, Fold.Folded>
  for has: {Fold.listed(fs, M.dep.name(hd)) == True{} : Bool}
  {Fold.unlisted.heads(hd <> tl, fs) == Fold.unlisted.heads(tl, fs) : List<&2, String>}
