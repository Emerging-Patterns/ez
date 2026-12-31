# A workspace may share a dependency. The root's ledger has one
# `[workspace.deps.<name>]` section for each, and a ledger of the workspace
# takes it with a `[deps.<name>]` section that says `workspace = true` and
# nothing else.
#
# Such a section is written out before the ledgers are joined: it becomes the
# shared entry, under its key, with a relative path to a repository written
# as the way there from that ledger's directory. So, when the workspace can
# be joined at all, the joint ledger of a workspace that shares a dependency
# is the joint ledger of the same workspace with that entry written out in
# every one of those sections. Everything planned from the joint ledger,
# ez.lock.toml among it, follows.
#
# A workspace that shares nothing is joined as it was before. A shared name
# that is also a member's `[package]` name is refused, naming both. A section
# that writes out another version than the one shared under its name is
# refused, naming both versions, whether or not any ledger takes the shared
# one; the same version written out is fine. A shared entry that no ledger
# takes is no problem, and `ez doctor` notes it.
#
# Not proved here: that the path written out is read back from the ledger's
# directory as the root reads the entry's; and that the `[workspace.deps]`
# table ez writes is read back as the entries it was written from.
import Base
import ../src/ledger/manifest.bend as M
import ../src/pkg/pkg.bend as K
import ../src/pkg/path.bend as P
import ../src/doctor/plan.bend as DP
import ../src/ws/joint.bend as J
import ../src/ws/shared.bend as Sh
import ../src/ws/doctor.bend as Doc
import ../src/ws/workspace.bend as W

# LAW: a workspace that can be joined is joined as the workspace with every
# shared section written out
law shared_written_out:
  for +shared: List<&2, M.Dep>
  for +root: M.Manifest
  for +ms: List<&2, J.Member>
  for +files: List<&2, K.Source>
  for ok: {String.is_empty(J.shared.why(shared, J.with.root(root, ms))) == True{} : Bool}
  {J.resolve.shared(shared, root, ms, files)
    == J.resolve(Sh.out.manifest(shared, "", root), J.shared.members(shared, ms), files) : J.Joint}

# LAW: and one that cannot is refused with the reason, and joined not at all
law shared_refused:
  for +shared: List<&2, M.Dep>
  for +root: M.Manifest
  for +ms: List<&2, J.Member>
  for +files: List<&2, K.Source>
  for no: {String.is_empty(J.shared.why(shared, J.with.root(root, ms))) == False{} : Bool}
  {J.resolve.shared(shared, root, ms, files) == J.Clash{J.shared.why(shared, J.with.root(root, ms))} : J.Joint}

# LAW: a section that says `workspace = true` alone, of a shared name, is the
# shared entry written from its ledger's directory, under its own key
law section_taken:
  for +shared: List<&2, M.Dep>
  for +dir: String
  for +dep: M.Dep
  for hit: {Sh.takes(shared, dep) == True{} : Bool}
  {Sh.out.dep(shared, dir, dep) == Sh.from(dir, M.dep.name(dep), M.find(shared, M.dep.name(dep))) : M.Dep}

# LAW: and every other section is left as it is
law section_kept:
  for +shared: List<&2, M.Dep>
  for +dir: String
  for +dep: M.Dep
  for miss: {Sh.takes(shared, dep) == False{} : Bool}
  {Sh.out.dep(shared, dir, dep) == dep : M.Dep}

# LAW: a shared path to a repository is read from the root: a ledger writes
# the way back to it from its own directory
law path_from_root:
  for +dir: String
  for +url: String
  for rev: String
  for tag: String
  for root: String
  for nar: String
  for vend: Bool
  {Sh.source.from(dir, M.Git{url, rev, tag, root, nar, vend})
    == M.Git{P.back(dir, P.anchor("", url)), rev, tag, root, nar, vend} : M.Source}

# LAW: a shared name that is a member's too is refused, naming both
law member_name_refused:
  for +shared: List<&2, M.Dep>
  for +dir: List<&2, String>
  for +name: String
  for ee: String
  for bb: String
  for hh: String
  for pa: String
  for pv: String
  for ds: List<&2, M.Dep>
  for ts: List<&2, M.Cli>
  for +ms: List<&2, J.Member>
  for named: {String.is_empty(name) == False{} : Bool}
  for hit: {Sh.has(shared, name) == True{} : Bool}
  {J.shared.both(shared, J.Member{dir, M.Manifest{name, ee, bb, hh, pa, pv, ds, ts}} <> ms)
    == "ez: " ++ name ++ " is both a dependency the workspace shares ([workspace.deps." ++ name ++
      "] in ez.toml) and a workspace member (the [package] name in " ++ J.ledger.at(dir) ++ "); rename one"
    : String}

# LAW: and a member whose name is shared by nothing is passed over
law member_name_free:
  for +shared: List<&2, M.Dep>
  for +dir: List<&2, String>
  for +name: String
  for ee: String
  for bb: String
  for hh: String
  for pa: String
  for pv: String
  for ds: List<&2, M.Dep>
  for ts: List<&2, M.Cli>
  for +ms: List<&2, J.Member>
  for miss: {Sh.has(shared, name) == False{} : Bool}
  {J.shared.both(shared, J.Member{dir, M.Manifest{name, ee, bb, hh, pa, pv, ds, ts}} <> ms)
    == J.shared.both(shared, ms) : String}

# LAW: the first section that asks for another version than the shared one is
# refused, naming its ledger and both versions
law other_version_refused:
  for +shared: List<&2, M.Dep>
  for +dir: List<&2, String>
  for +dep: M.Dep
  for +rest: List<&2, M.Dep>
  for off: {J.shared.differs(shared, W.segs.text(dir), dep) == True{} : Bool}
  {J.shared.odd.deps(shared, dir, dep <> rest)
    == J.shared.odd.why(J.ledger.at(dir), dep, M.find(shared, M.dep.name(dep))) : String}

# LAW: and one that does not is passed over
law same_version_passes:
  for +shared: List<&2, M.Dep>
  for +dir: List<&2, String>
  for +dep: M.Dep
  for +rest: List<&2, M.Dep>
  for same: {J.shared.differs(shared, W.segs.text(dir), dep) == False{} : Bool}
  {J.shared.odd.deps(shared, dir, dep <> rest) == J.shared.odd.deps(shared, dir, rest) : String}

# LAW: a section that says `workspace = true` writes no version out
law taken_never_differs:
  for +shared: List<&2, M.Dep>
  for +dir: String
  for +name: String
  for +hash: String
  for +entry: String
  for +path: String
  for +nv: String
  {J.shared.differs(shared, dir, M.Dep{name, hash, entry, M.Member{path, nv}}) == False{} : Bool}

# LAW: a workspace that shares nothing is joined as it was before
law nothing_shared:
  for +root: M.Manifest
  for +ms: List<&2, J.Member>
  for +files: List<&2, K.Source>
  {J.resolve.shared([], root, ms, files) == J.resolve(root, ms, files) : J.Joint}

# LAW: a shared name that no ledger takes is listed as unused
law unused_listed:
  for +dep: M.Dep
  for +rest: List<&2, M.Dep>
  for +ms: List<&2, J.Member>
  for none: {List.is_empty(&2, String, J.users(ms, M.dep.name(dep))) == True{} : Bool}
  {J.unused(dep <> rest, ms) == M.dep.name(dep) <> J.unused(rest, ms) : List<&2, String>}

# LAW: and one that a ledger takes is not
law used_passed:
  for +dep: M.Dep
  for +rest: List<&2, M.Dep>
  for +ms: List<&2, J.Member>
  for some: {List.is_empty(&2, String, J.users(ms, M.dep.name(dep))) == False{} : Bool}
  {J.unused(dep <> rest, ms) == J.unused(rest, ms) : List<&2, String>}

# LAW: a note on a shared entry no ledger takes is no problem
law unused_note_passes:
  for +names: List<&2, String>
  {DP.wrong(Doc.unused.notes(names)) == False{} : Bool}
