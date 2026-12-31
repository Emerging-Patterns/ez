# a ledger folded back asks for what the plan's ledger asked for. A command
# plans over the workspace written out, lock included, and folds the ledgers
# it writes; folding a section to `workspace = true` is right only if writing
# it out again, with the entries the fold used, gives the declaration the
# plan had, as the root reads it. The premises: the plan's ledger is written
# out, and each shared repository named by a path is the same taken to the
# ledger's directory and back, which holds of a directory of plain names
# (laws/PathThereAndBack.bend).
import Base
import ../src/ledger/manifest.bend as M
import ../src/pkg/path.bend as P
import ../src/ws/shared.bend as Sh
import ../src/ws/joint.bend as J
import ../src/ws/folded.bend as Fold
import ./defs/FoldsBack.bend as D
import ./defs/PlainNames.bend as N

# LAW: a section folded and written out again asks for what it asked for
law section_declares_the_same:
  for +was: List<&2, M.Dep>
  for +shared: List<&2, M.Dep>
  for +dir: String
  for +dep: M.Dep
  for +own: Bool
  for +key: String
  for +plan: {Sh.takes(shared, dep) == False{} : Bool}
  for +round: {D.rounds(dir, shared) == True{} : Bool}
  {Fold.same.decl(J.dep.at(dir, dep),
      J.dep.at(dir, Sh.out.dep(shared, dir, Fold.fold.dep(was, shared, dir, own, key, dep)))) == True{} : Bool}

# LAW: and so does every section of a ledger, one for one
law ledger_declares_the_same:
  for +ds: List<&2, M.Dep>
  for +was: List<&2, M.Dep>
  for +shared: List<&2, M.Dep>
  for +dir: String
  for +own: Bool
  for +key: String
  for +plan: {D.written(shared, ds) == True{} : Bool}
  for +round: {D.rounds(dir, shared) == True{} : Bool}
  {D.alike(dir, ds, Sh.out.deps(shared, dir, Fold.fold.deps(was, shared, dir, own, key, ds))) == True{} : Bool}

# LAW: a repository named by a path is the same taken to a directory of plain
# names and back
law path_entry_rounds:
  for +dir: String
  for +url: String
  for +rev: String
  for +tag: String
  for +root: String
  for +nar: String
  for +vend: Bool
  for +names: {N.plain(dir) == True{} : Bool}
  for +rel: {P.fixed(url) == False{} : Bool}
  for +kept: {P.fixed(P.anchor("", url)) == False{} : Bool}
  for +way: {P.fixed(P.back(dir, P.anchor("", url))) == False{} : Bool}
  {D.round.src(dir, M.Git{url, rev, tag, root, nar, vend}) == True{} : Bool}
