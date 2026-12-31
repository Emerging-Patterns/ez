# ws/still: the import lines `ez remove` in a workspace would leave with no
# name. The remove refuses while a file of the package it runs in still
# imports what was named for that package before the remove and is not after
# it, whoever else records it (laws/WorkspaceRemoveStillImported.bend). What
# is named for a package, which files are its own, and what a file imports
# are what `ez doctor` reports each member's drift over (ws/doctor.bend): the
# package's ledger, and every name a member is imported by.
import Base
import ../doctor/plan.bend as DP
import ../ledger/manifest.bend as M
import ../lock/world.bend as LW
import ./workspace.bend as W
import ./joint.bend as J
import ./doctor.bend as Doc

# the ledger found for a directory, once it is known whether it is this one
def ledger.at(found: Bool, ds: List<&2, M.Dep>, rest: List<&2, M.Dep>) -> List<&2, M.Dep>:
  match found:
    case True{}:
      ds
    case False{}:
      rest

# the dependencies the ledger in `rel` records
def ledger(ms: List<&2, J.Member>, +rel: List<&2, String>) -> List<&2, M.Dep>:
  match ms:
    case []:
      []
    case J.Member{dir, mm} <> tl:
      rest = ledger(tl, rel)
      ledger.at(W.segs.eq(dir, rel), J.deps.of(mm), rest)

# what is named for the package in `rel`, as doctor counts it
def named(+ms: List<&2, J.Member>, +rel: List<&2, String>) -> List<&2, String>:
  Doc.named(ledger(ms, rel), Doc.nvs.of(ms))

# what was named for `rel`, the members read as `was`, and is not among
# `after`
def gone.from(was: J.Read, +rel: List<&2, String>, +after: List<&2, String>) -> List<&2, String>:
  match was:
    case J.Unread{_why}:
      []
    case J.Read{ms}:
      DP.missing(named(ms, rel), after)

# what is named for `rel` when the members are read as `was`, and no longer
# when they are read as `now`. Members that cannot be read as `now` have
# nothing to compare, and the lock after the remove says why.
def gone(was: J.Read, now: J.Read, +rel: List<&2, String>) -> List<&2, String>:
  match now:
    case J.Unread{_why}:
      []
    case J.Read{ms}:
      gone.from(was, rel, named(ms, rel))

# every member's directory, none when the members cannot be read
def dirs(rd: J.Read) -> List<&2, List<&2, String>>:
  match rd:
    case J.Unread{_why}:
      []
    case J.Read{ms}:
      Doc.dirs.of(ms)

# a name kept when it is among the imports
def among.put(hit: Bool, item: String, rest: List<&2, String>) -> List<&2, String>:
  match hit:
    case True{}:
      item <> rest
    case False{}:
      rest

# the names removed that are among the imports
def among(removed: List<&2, String>, +imports: List<&2, String>) -> List<&2, String>:
  match removed:
    case []:
      []
    case +hd <> tl:
      rest = among(tl, imports)
      among.put(DP.has(imports, hd), hd, rest)

# how a file that still imports what is removed reads
def line(+at: String, +what: String, +ledger: String) -> String:
  "ez: " ++ at ++ " still imports " ++ what ++ ", which " ++ ledger ++ " would no longer name"

# a file's line, naming the first of what it still imports
def said(found: List<&2, String>, +at: String, +ledger: String) -> List<&2, String>:
  match found:
    case []:
      []
    case hd <> _tl:
      [line(at, hd, ledger)]

# the lines of one file
def one(src: LW.Source, +removed: List<&2, String>, +ledger: String) -> List<&2, String>:
  LW.Source{+at, text} = src
  said(among(removed, DP.imports([LW.Source{at, text}])), at, ledger)

# a line for every file that still imports something removed
def lines(fs: List<&2, LW.Source>, +removed: List<&2, String>, +ledger: String) -> List<&2, String>:
  match fs:
    case []:
      []
    case hd <> tl:
      rest = lines(tl, removed, ledger)
      List.append(&2, String, one(hd, removed, ledger), rest)

# the lines for the package in `rel`, over the files git lists under the
# root, when its members are read as `now`
def of.listed(listing: LW.Listing, was: J.Read, +now: J.Read, +rel: List<&2, String>) -> List<&2, String>:
  match listing:
    case LW.Unlisted{_why}:
      []
    case LW.Listed{fs}:
      +removed = gone(was, now, rel)
      lines(Doc.own.files(rel, dirs(now), fs), removed, J.ledger.at(rel))

# the lines said, one a line
def joined(ls: List<&2, String>) -> String:
  match ls:
    case []:
      ""
    case hd <> tl:
      +rest = joined(tl)
      hd ++ Bool.pick(String, String.is_empty(rest), "", "\n" ++ rest)

# the refusal's lines: a line for each of the first three files, and how many
# more there are
def why(ls: List<&2, String>) -> String:
  match ls:
    case a <> b <> c <> d <> tl:
      joined([a, b, c, "ez: and " ++ Nat.show(List.length(&2, String, d <> tl)) ++ " more"])
    case _:
      joined(ls)
