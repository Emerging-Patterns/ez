# A workspace member with no published name is imported by its hash, which
# every edit moves. With no lock of the time, a line with an older hash asks
# the hub for a package it does not serve. When `ez lock` refuses on that, with
# or without `--upgrade`, it also names the members a line with the hash can
# mean, each with what it is now, and the files that import it. A line can mean
# a member that has every file imported under the hash and whose package holds
# none of the files that import it, since its hash would then hold itself. A
# file in a member's folder that is no file of its package, a test say, leaves
# the member among them. When there is no such member the reason stays as it
# was: the hash is then a package from git or the hub. ez rewrites nothing,
# since which member was meant is not known. A lock that goes through, and one
# that refuses with a reason about something else, reads nothing for this.
#
# `R.hinted` decides it from the plan, the workspace and the files git listed.
# That lock/run.bend hands it those is IO and trusted (src/ez/app.bend).
import Base
import ../src/ledger/manifest.bend as M
import ../src/lock/book.bend as Book
import ../src/lock/lock.bend as L
import ../src/lock/plan.bend as LP
import ../src/lock/world.bend as LW
import ../src/pkg/path.bend as Path
import ../src/pkg/pkg.bend as K
import ../src/pub/plan.bend as PP
import ../src/ws/joint.bend as J
import ../src/ws/unserved.bend as R
import ../src/ws/up.bend as U
import ../src/ws/workspace.bend as W

# LAW: the reason for a hash the ledger does not name and the hub does not
# serve begins the way this reads it, whatever the hub said
law every_unserved_hash_is_read:
  for +file: String
  for +hash: String
  for +path: String
  for +tl: List<&2, R.Line>
  for +hub: String
  for +why: String
  {R.asked(R.Line{file, hash, path} <> tl, LW.hub.why(False{}, hash, hub, why)) == hash : String}

# LAW: every file's imports of a package by hash are lines
law every_file_is_read:
  for +before: List<&2, K.Source>
  for +at: String
  for +text: String
  for +behind: List<&2, K.Source>
  {R.lines(List.append(&2, K.Source, before, K.Source{at, text} <> behind))
    == List.append(&2, R.Line, R.lines(before),
      List.append(&2, R.Line, R.lines.file(at, K.header(text)), R.lines(behind))) : List<&2, R.Line>}

# LAW: a package imported by hash is a line with its file, hash and path
law an_import_by_hash_is_a_line:
  for +file: String
  for +spec: String
  for +tl: List<&2, String>
  for +hub: {K.is_hub(spec) == True{} : Bool}
  {R.lines.file(file, spec <> tl)
    == R.Line{file, L.spec.hash(spec), String.drop(spec, Nat.add(1n, String.length(L.spec.hash(spec))))}
      <> R.lines.file(file, tl) : List<&2, R.Line>}

# LAW: the paths asked of a member are those of the lines with the hash
law the_paths_are_those_of_the_hash:
  for +file: String
  for +hash: String
  for +path: String
  for +tl: List<&2, R.Line>
  {R.paths(R.Line{file, hash, path} <> tl, hash) == path <> R.paths(tl, hash) : List<&2, String>}

# LAW: a member is named exactly when it has every one of them and none of the
# files that import them is a file of its package, and each member is asked
law a_member_is_named_exactly_when_a_line_can_mean_it:
  for +name: String
  for +dir: String
  for +now: String
  for +root: String
  for +fs: List<&2, String>
  for +rest: List<&2, R.Cand>
  for +paths: List<&2, String>
  for +by: List<&2, String>
  {R.named(R.Cand{name, dir, now, root, fs} <> rest, paths, by)
    == R.named.put(Bool.and(R.holds(fs, paths), Bool.not(R.itself(root, fs, by))),
      R.Cand{name, dir, now, root, fs}, R.named(rest, paths, by)) : List<&2, R.Cand>}

# LAW: a package holds a file that imports the hash when it holds any of them
law holding_one_of_them_is_enough:
  for +root: String
  for +fs: List<&2, String>
  for +file: String
  for +by: List<&2, String>
  {R.itself(root, fs, file <> by) == Bool.or(R.among(R.homes(root, fs), file), R.itself(root, fs, by)) : Bool}

# LAW: a package's files are where its paths lead from its root, whatever the
# member's folder
law every_file_of_the_package_has_its_place:
  for +root: String
  for +file: String
  for +files: List<&2, String>
  {R.homes(root, file <> files) == Path.join(root, file) <> R.homes(root, files) : List<&2, String>}

# LAW: a member that has them all is among those named
law a_member_that_holds_them_is_named:
  for +cand: R.Cand
  for +rest: List<&2, R.Cand>
  {R.named.put(True{}, cand, rest) == cand <> rest : List<&2, R.Cand>}

# LAW: and one that lacks one is not
law a_member_that_lacks_one_is_not:
  for +cand: R.Cand
  for +rest: List<&2, R.Cand>
  {R.named.put(False{}, cand, rest) == rest : List<&2, R.Cand>}

# LAW: to have every path is to have each of them
law holding_every_path_is_holding_each:
  for +files: List<&2, String>
  for +path: String
  for +paths: List<&2, String>
  {R.holds(files, path <> paths) == Bool.and(R.among(files, path), R.holds(files, paths)) : Bool}

# LAW: every member of the workspace is one that can be named
law every_member_is_a_candidate:
  for +before: List<&2, J.Member>
  for +mb: J.Member
  for +behind: List<&2, J.Member>
  for +tree: List<&2, K.Source>
  {R.cands(List.append(&2, J.Member, before, mb <> behind), tree)
    == List.append(&2, R.Cand, R.cands(before, tree),
      List.append(&2, R.Cand, R.cand(mb, tree), R.cands(behind, tree))) : List<&2, R.Cand>}

# LAW: a member's files are those of its package, and it is written by its
# hash, or by its published name when it has one
law a_member_is_its_walk:
  for +hash: String
  for +root: String
  for +fs: List<&2, K.Source>
  for +sums: List<&2, K.Item>
  for +name: String
  for +dir: String
  {R.cand.walked(K.Walked{hash, root, fs, sums}, PP.ByHash{}, name, dir)
    == [R.Cand{name, dir, hash, root, R.items(sums)}] : List<&2, R.Cand>}

# LAW: a member with a published name is written by that name
law a_published_member_is_written_by_name:
  for +hash: String
  for +root: String
  for +fs: List<&2, K.Source>
  for +sums: List<&2, K.Item>
  for +nv: String
  for +name: String
  for +dir: String
  {R.cand.walked(K.Walked{hash, root, fs, sums}, PP.ByName{nv}, name, dir)
    == [R.Cand{name, dir, nv, root, R.items(sums)}] : List<&2, R.Cand>}

# LAW: every file of a member's package counts as one it has
law every_file_of_the_package_counts:
  for +at: String
  for +sum: String
  for +tl: List<&2, K.Item>
  {R.items(K.Item{at, sum} <> tl) == at <> R.items(tl) : List<&2, String>}

# LAW: each named member is written out, with its name, its directory and what
# it is now
law every_named_member_is_shown:
  for +name: String
  for +dir: String
  for +now: String
  for +root: String
  for +fs: List<&2, String>
  for +tl: List<&2, R.Cand>
  {R.shown.all(R.Cand{name, dir, now, root, fs} <> tl)
    == ("\n  " ++ name ++ " (" ++ M.root.or(dir) ++ ") is " ++ now) ++ R.shown.all(tl) : String}

# LAW: what is said of a hash is of the members that a line with it can mean,
# and of the files that import it
law the_members_named_are_of_the_hash:
  for +ls: List<&2, R.Line>
  for +cs: List<&2, R.Cand>
  for +hash: String
  {R.about(ls, cs, hash)
    == R.more(R.named(cs, R.paths(ls, hash), R.files(ls, hash)), hash, R.files(ls, hash)) : String}

# LAW: each file that imports the hash is said, once
law a_file_that_imports_it_is_said:
  for +file: String
  for +hash: String
  for +path: String
  for +tl: List<&2, R.Line>
  {R.files(R.Line{file, hash, path} <> tl, hash)
    == R.once.put(R.among(R.files(tl, hash), file), file, R.files(tl, hash)) : List<&2, String>}

# LAW: with no member to name the reason stays as it was
law no_member_nothing_more:
  for +es: List<&2, LP.Effect>
  for +why: String
  for +hash: String
  for +by: List<&2, String>
  {R.told(LP.Plan{es, LP.Refused{why}}, R.more([], hash, by)) == LP.Plan{es, LP.Refused{why}} : LP.Plan}

# LAW: nothing is written for it: the plan keeps its effects and still refuses
law only_the_reason_changes:
  for +es: List<&2, LP.Effect>
  for +why: String
  for +text: String
  {R.told(LP.Plan{es, LP.Refused{why}}, text) == LP.Plan{es, LP.Refused{why ++ text}} : LP.Plan}

# LAW: a lock that goes through says nothing more
law a_lock_that_goes_through_is_left_alone:
  for +es: List<&2, LP.Effect>
  for +text: String
  {R.told(LP.Plan{es, LP.Success{}}, text) == LP.Plan{es, LP.Success{}} : LP.Plan}

# LAW: a reason that is of no imported hash is left alone, whatever the members
law another_reason_is_left_alone:
  for +ls: List<&2, R.Line>
  for +ms: List<&2, J.Member>
  for +tree: List<&2, K.Source>
  for +hash: String
  for +pl: LP.Plan
  {R.hinted.at(True{}, ls, ms, tree, hash, pl) == pl : LP.Plan}

# LAW: the reason for a hash the hub does not serve is one that is looked into,
# so reading nothing for the others leaves none of these out
law an_unserved_hash_is_looked_into:
  for +digest: String
  for +hub: String
  for +why: String
  {R.worth(LW.hub.why(False{}, "0x" ++ digest, hub, why)) == True{} : Bool}

# LAW: such a reason has a workspace's plan judged by its own lines, members
# and files
law a_workspace_lock_is_judged:
  for +book: Book.Book
  for +spec: W.Spec
  for +fs: List<&2, J.Found>
  for +lock: String
  for +listing: LW.Listing
  for +pl: LP.Plan
  for +look: {R.worth(R.why.of(pl)) == True{} : Bool}
  {R.hinted(U.Back{book, spec, fs, lock}, listing, pl) == R.hinted.files(book, fs, R.own(listing), pl) : LP.Plan}

# LAW: the hash is the one the reason is of, and the members are the workspace's
law the_judging:
  for +book: Book.Book
  for +fs: List<&2, J.Found>
  for +files: List<&2, K.Source>
  for +pl: LP.Plan
  {R.hinted.files(book, fs, files, pl)
    == R.hinted.at(String.is_empty(R.asked(R.lines(files), R.why.of(pl))), R.lines(files), J.written(book, fs),
      J.tree(fs, files), R.asked(R.lines(files), R.why.of(pl)), pl) : LP.Plan}

# LAW: and what is said of it follows the reason
law a_named_hash_is_told:
  for +ls: List<&2, R.Line>
  for +ms: List<&2, J.Member>
  for +tree: List<&2, K.Source>
  for +hash: String
  for +pl: LP.Plan
  {R.hinted.at(False{}, ls, ms, tree, hash, pl) == R.told(pl, R.about(ls, R.cands(ms, tree), hash)) : LP.Plan}

# LAW: a project of its own has no member to name
law a_lone_project_is_left_alone:
  for +listing: LW.Listing
  for +pl: LP.Plan
  {R.hinted(U.Alone{}, listing, pl) == pl : LP.Plan}

# LAW: a lock that goes through comes back as it is, whatever the workspace and
# its files: nothing is read for it
law a_lock_that_goes_through_is_read_for_nothing:
  for +back: U.Back
  for +listing: LW.Listing
  for +es: List<&2, LP.Effect>
  {R.hinted(back, listing, LP.Plan{es, LP.Success{}}) == LP.Plan{es, LP.Success{}} : LP.Plan}

# LAW: and so does a refusal whose reason does not begin as one about a hash
law a_refusal_about_something_else_is_read_for_nothing:
  for +back: U.Back
  for +listing: LW.Listing
  for +es: List<&2, LP.Effect>
  for +why: String
  for +other: {String.starts_with(why, "ez: 0x") == False{} : Bool}
  {R.hinted(back, listing, LP.Plan{es, LP.Refused{why}}) == LP.Plan{es, LP.Refused{why}} : LP.Plan}
