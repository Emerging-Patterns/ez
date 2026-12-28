# `ez tool run`, `install`, `upgrade` and `sync` build a pinned tool only as
# ez.toml asks for it now. When a `[tools.*]` section was edited and `ez lock`
# not run since, the lock pins what the section used to ask for, so the
# command refuses and says to run `ez lock`. It never builds the old pin in
# the new one's place.
#
# The lock pins what a section asks for when the two name the same `entry` and
# the same `bin`, and the lock's source answers the section's: the same hub
# name, or the same repo and tag, and the same commit, root and NAR hash where
# the section gives them (laws/AskReadsWithItsPin.bend). `ez lock` writes each
# tool as ez.toml asks for it, with what it resolved
# (laws/LockRecordsItsPins.bend), so a section nobody edited since is not
# refused, and neither is one that was locked again.
import Base
import ../src/toml/toml.bend as T
import ../src/ledger/manifest.bend as M
import ../src/lock/book.bend as Book
import ../src/tool/world.bend as TW
import ../src/tool/plan.bend as TP

# LAW: a target whose section the lock does not pin as it is now is refused
law edited_pin_refused:
  for +w: TW.World
  for +m: M.Manifest
  for +ss: List<&2, T.Sect>
  for led: {TW.project(w) == M.Good{m} : M.Read}
  for named: {TP.unpinned(m, TW.target(w)) == False{} : Bool}
  for lock: {TW.lock(w) == Some{ss} : Maybe<&2, List<&2, T.Sect>>}
  for edited: {Book.tool.held("", M.tool.find(TP.tools.of(m), TW.target(w)), TP.pin.in(ss, TW.target(w)))
    == False{} : Bool}
  {TP.refuses(w) == True{} : Bool}

# LAW: a sync is refused when any section is one, wherever it stands, so it
# installs none of them
law edited_sync_refused:
  for +text: String
  for +body: String
  for +m: M.Manifest
  for +ts1: List<&2, M.Cli>
  for +h: M.Cli
  for +ts2: List<&2, M.Cli>
  for led: {TW.project.of(Book.of.files(Some{text}, "", Some{body})) == M.Good{m} : M.Read}
  for tools: {TP.tools.of(m) == List.append(&2, M.Cli, ts1, h <> ts2) : List<&2, M.Cli>}
  for edited: {Book.tool.held("", h, TP.pin.in(T.sects(T.parse(body)), M.tool.name(h))) == False{} : Bool}
  {TP.sync.refuses(TP.sync(Some{text}, Some{body})) == True{} : Bool}

# LAW: a section the lock pins as it is names the lock's `entry`
law held_entry:
  for +dir: String
  for +asked: M.Cli
  for +rec: M.Cli
  for +yes: {Book.tool.held(dir, asked, rec) == True{} : Bool}
  {M.tool.entry(asked) == M.tool.entry(rec) : String}

# LAW: and its `bin`
law held_bin:
  for +dir: String
  for +asked: M.Cli
  for +rec: M.Cli
  for +yes: {Book.tool.held(dir, asked, rec) == True{} : Bool}
  {M.tool.bin(asked) == M.tool.bin(rec) : String}

# LAW: and asks for a source the lock's answers
law held_source:
  for +dir: String
  for +asked: M.Cli
  for +rec: M.Cli
  for +yes: {Book.tool.held(dir, asked, rec) == True{} : Bool}
  {Book.source.answers(dir, M.tool.source(asked), M.tool.source(rec)) == True{} : Bool}

# LAW: a git tool that gives no more than its repo and tag is held by the
# commit, root and NAR hash `ez lock` resolved for it
law locked_git_held:
  for +n: String
  for +e: String
  for +b: String
  for +url: String
  for +rev: String
  for +tag: String
  for +root: String
  for +nar: String
  for +va: Bool
  for +vr: Bool
  for repo: {String.is_empty(url) == False{} : Bool}
  {Book.tool.held("", M.Cli{n, e, b, M.Git{url, "", tag, "", "", va}},
    M.Cli{n, e, b, M.Git{url, rev, tag, root, nar, vr}}) == True{} : Bool}

# LAW: and still is once those are read into it
law locked_git_filled_held:
  for +n: String
  for +e: String
  for +b: String
  for +url: String
  for +rev: String
  for +tag: String
  for +root: String
  for +nar: String
  for +va: Bool
  for +vr: Bool
  for repo: {String.is_empty(url) == False{} : Bool}
  {Book.tool.held("", M.Cli{n, e, b, M.Git{url, rev, tag, M.root.or(root), nar, va}},
    M.Cli{n, e, b, M.Git{url, rev, tag, M.root.or(root), nar, vr}}) == True{} : Bool}

# LAW: a hub tool is held by its own name
law locked_hub_held:
  for +n: String
  for +e: String
  for +b: String
  for +nv: String
  for named: {String.is_empty(nv) == False{} : Bool}
  {Book.tool.held("", M.Cli{n, e, b, M.Hub{nv}}, M.Cli{n, e, b, M.Hub{nv}}) == True{} : Bool}
