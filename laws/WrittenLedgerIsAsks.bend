# The ez.toml a command writes says what was asked for, and nothing that was
# resolved: a hub package is its `<name>@<version>`, and a git source its repo
# and its tag, or its commit when it was asked for with no tag. The hash, the
# NAR hash, the root, a tag's commit and an entry nobody gave are in the
# lock (laws/LockRecordsItsPins.bend), and reading the two files together
# gives the whole ledger back (laws/WrittenLedgerReadsBack.bend).
#
# What a person did say stays. A git source's entry is written when they gave
# one, on the command line or in ez.toml's own section. A package asked for by
# its hash alone keeps the hash, which is the ask. `vendor` says what to
# commit. A tool's entry and binary are never resolved, so they are always the
# ask's own, and a tool nothing has pinned yet stays as it was written. A
# workspace member's section holds no pin. And nothing else in the file
# changes: the `[package]` table, the names, and their order.
#
# These laws are over `Asks.ledger`, the ledger whose text `ez add` and `ez
# remove` write (laws/AddDependencyIdempotent.bend,
# laws/RemoveDependencyIdempotent.bend), also in the members an add moves
# (laws/WorkspaceAddMovesMembers.bend), and an upgrade that moved a pin
# (`upgrade_writes_asks`), also in a workspace (`member_upgrade_writes_asks`,
# `root_upgrade_writes_asks`). `ez lock` and `ez fetch` leave ez.toml alone.
import Base
import ../src/ledger/manifest.bend as M
import ../src/lock/plan.bend as P
import ../src/lock/world.bend as W
import ../src/lock/book.bend as Book
import ../src/lock/asks.bend as Asks
import ../src/add/world.bend as A
import ../src/add/plan.bend as AP
import ../src/ledger/render.bend as Rend
import ../src/ws/workspace.bend as WWorkspace
import ../src/ws/joint.bend as J
import ../src/ws/up.bend as UUp
import ./defs/LockInputs.bend as D1
import ./defs/WorldAfterLock.bend as D2

# ---------------------------------------------------------------------------
# a dependency

# LAW: a hub package with a name is written as its name
law hub_is_its_name:
  for +was: List<&2, M.Dep>
  for +name: String
  for hash: String
  for entry: String
  for +nv: String
  for named: {String.is_empty(nv) == False{} : Bool}
  {Asks.dep.ask(was, M.Dep{name, hash, entry, M.Hub{nv}}) == M.Dep{name, "", "", M.Hub{nv}} : M.Dep}

# LAW: and one with none as its hash and its entry
law hub_is_its_hash:
  for +was: List<&2, M.Dep>
  for +name: String
  for hash: String
  for entry: String
  {Asks.dep.ask(was, M.Dep{name, hash, entry, M.Hub{""}}) == M.Dep{name, hash, entry, M.Hub{""}} : M.Dep}

# LAW: a git source with a tag is written as its repo and its tag, with no
# commit
law git_is_its_tag:
  for +was: List<&2, M.Dep>
  for +name: String
  for hash: String
  for +entry: String
  for url: String
  for rev: String
  for +tag: String
  for root: String
  for nar: String
  for vend: Bool
  for tagged: {String.is_empty(tag) == False{} : Bool}
  {Asks.dep.ask(was, M.Dep{name, hash, entry, M.Git{url, rev, tag, root, nar, vend}})
    == M.Dep{name, "", Asks.entry.ask(Asks.gave(was, name), entry), M.Git{url, "", tag, ".", "", vend}} : M.Dep}

# LAW: and one with no tag as its repo and its commit
law git_is_its_commit:
  for +was: List<&2, M.Dep>
  for +name: String
  for hash: String
  for +entry: String
  for url: String
  for rev: String
  for root: String
  for nar: String
  for vend: Bool
  {Asks.dep.ask(was, M.Dep{name, hash, entry, M.Git{url, rev, "", root, nar, vend}})
    == M.Dep{name, "", Asks.entry.ask(Asks.gave(was, name), entry), M.Git{url, rev, "", ".", "", vend}} : M.Dep}

# LAW: a workspace member's section is written as it was
law member_as_it_was:
  for +was: List<&2, M.Dep>
  for +name: String
  for hash: String
  for entry: String
  for path: String
  for nv: String
  {Asks.dep.ask(was, M.Dep{name, hash, entry, M.Member{path, nv}}) == M.Dep{name, hash, entry, M.Member{path, nv}}
    : M.Dep}

# LAW: the entry of a git source is written exactly when it was given
law entry_when_given:
  for given: Bool
  for +entry: String
  {Asks.entry.ask(given, entry) == Bool.pick(String, given, entry, "") : String}

# LAW: `ez add` was given one exactly when its command line named one
law add_gives_its_entry:
  for +w: A.World
  {Asks.gave(AP.asks(w), AP.name(w)) == Bool.not(String.is_empty(A.entry.arg(w))) : Bool}

# LAW: and another dependency's was given exactly when ez.toml's own section
# has it
law add_keeps_given_entries:
  for +w: A.World
  for +name: String
  for other: {String.eq(AP.name(w), name) == False{} : Bool}
  {Asks.gave(AP.asks(w), name) == Asks.gave(Asks.written(A.ledger(w)), name) : Bool}

# ---------------------------------------------------------------------------
# a tool

# LAW: a tool that holds its pin is written with none, its entry and binary
# kept: by its tag
law tool_is_its_tag:
  for name: String
  for entry: String
  for bin: String
  for url: String
  for +rev: String
  for +tag: String
  for root: String
  for +nar: String
  for vend: Bool
  for erev: {String.is_empty(rev) == False{} : Bool}
  for enar: {String.is_empty(nar) == False{} : Bool}
  for tagged: {String.is_empty(tag) == False{} : Bool}
  {Asks.tool.ask(M.Cli{name, entry, bin, M.Git{url, rev, tag, root, nar, vend}})
    == M.Cli{name, entry, bin, M.Git{url, "", tag, ".", "", vend}} : M.Cli}

# LAW: or, with no tag, by its commit
law tool_is_its_commit:
  for name: String
  for entry: String
  for bin: String
  for url: String
  for +rev: String
  for root: String
  for +nar: String
  for vend: Bool
  for erev: {String.is_empty(rev) == False{} : Bool}
  for enar: {String.is_empty(nar) == False{} : Bool}
  {Asks.tool.ask(M.Cli{name, entry, bin, M.Git{url, rev, "", root, nar, vend}})
    == M.Cli{name, entry, bin, M.Git{url, rev, "", ".", "", vend}} : M.Cli}

# LAW: one that does not is written as it was
law open_tool_as_it_was:
  for name: String
  for entry: String
  for bin: String
  for +src: M.Source
  for open: {Book.source.whole(src) == False{} : Bool}
  {Asks.tool.ask(M.Cli{name, entry, bin, src}) == M.Cli{name, entry, bin, src} : M.Cli}

# ---------------------------------------------------------------------------
# the rest of the file

# LAW: every dependency is written so, found under the name it had
law each_dep_is_its_ask:
  for +was: List<&2, M.Dep>
  for ds: List<&2, M.Dep>
  for +name: String
  {M.find(Asks.deps.ask(was, ds), name) == Asks.dep.ask(was, M.find(ds, name)) : M.Dep}

# LAW: and every tool
law each_tool_is_its_ask:
  for ts: List<&2, M.Cli>
  for +name: String
  {M.tool.find(Asks.tools.ask(ts), name) == Asks.tool.ask(M.tool.find(ts, name)) : M.Cli}

# the names of a list of dependencies, in order. Law vocabulary: ez never
# calls it.
def dep.names(ds: List<&2, M.Dep>) -> List<&2, String>:
  match ds:
    case []:
      []
    case hd <> tl:
      M.dep.name(hd) <> dep.names(tl)

# the names of a list of tools, in order. Law vocabulary.
def tool.names(ts: List<&2, M.Cli>) -> List<&2, String>:
  match ts:
    case []:
      []
    case hd <> tl:
      M.tool.name(hd) <> tool.names(tl)

# LAW: the dependencies keep their names and their order
law deps_keep_order:
  for +was: List<&2, M.Dep>
  for ds: List<&2, M.Dep>
  {dep.names(Asks.deps.ask(was, ds)) == dep.names(ds) : List<&2, String>}

# LAW: and so do the tools
law tools_keep_order:
  for ts: List<&2, M.Cli>
  {tool.names(Asks.tools.ask(ts)) == tool.names(ts) : List<&2, String>}

# LAW: and the `[package]` table is as it was
law package_as_it_was:
  for +was: List<&2, M.Dep>
  for name: String
  for entry: String
  for bin: String
  for hub: String
  for pubas: String
  for pubver: String
  for ds: List<&2, M.Dep>
  for ts: List<&2, M.Cli>
  {Asks.ledger(was, M.Manifest{name, entry, bin, hub, pubas, pubver, ds, ts})
    == M.Manifest{name, entry, bin, hub, pubas, pubver, Asks.deps.ask(was, ds), Asks.tools.ask(ts)} : M.Manifest}

# ---------------------------------------------------------------------------
# an upgrade

# LAW: the ez.toml an upgrade writes is the asks of the ledger it moved to,
# the entries those ez.toml's own sections gave
law upgrade_writes_asks:
  for +w: W.World
  for +mm: M.Manifest
  for +text: String
  for made: {P.ledger.next(w) == M.Good{mm} : M.Read}
  for put: {P.put(w, "ez.toml") == P.Put{text} : P.Wrote}
  for miss: {D2.found.miss(D1.found(w), "ez.toml") == True{} : Bool}
  {text == Asks.show(Asks.written(W.ledger.of(w)), mm) : String}

# LAW: and in a workspace, so is the ez.toml it writes for each member whose
# ledger moved, the entries that member's own sections gave
law member_upgrade_writes_asks:
  for +own: WWorkspace.Ledger
  for +book: Book.Book
  for +dirs: List<&2, List<&2, String>>
  for +joint: M.Manifest
  for +mm: M.Manifest
  for good: {Book.read(book) == M.Good{mm} : M.Read}
  for member: {WWorkspace.has(dirs, WWorkspace.ledger.dir(own)) == True{} : Bool}
  for moved: {String.eq(Rend.show(mm), Rend.show(UUp.ledger.back(mm, joint))) == False{} : Bool}
  {UUp.found.write(Some{own}, book, dirs, joint)
    == [P.Write{WWorkspace.segs.text(WWorkspace.ledger.dir(own)) ++ "/ez.toml",
      Asks.show(Asks.written(Some{book}), UUp.ledger.back(mm, joint))}]
    : List<&2, P.Effect>}

# LAW: and the root's, before the members', with its `[workspace]` table
law root_upgrade_writes_asks:
  for own: Bool
  for +dirs: List<&2, List<&2, String>>
  for +book: Book.Book
  for +spec: WWorkspace.Spec
  for +fs: List<&2, J.Found>
  for +joint: M.Manifest
  for +mm: M.Manifest
  for good: {Book.read(book) == M.Good{mm} : M.Read}
  for moved: {String.eq(Rend.show(mm), Rend.show(UUp.ledger.back(mm, joint))) == False{} : Bool}
  {UUp.writes.members(WWorkspace.Members{own, dirs}, book, spec, fs, joint)
    == P.Write{"ez.toml", UUp.root.text(Asks.ledger(Asks.written(Some{book}), UUp.ledger.back(mm, joint)),
      UUp.spec.moved(spec, Book.held(book), joint), WWorkspace.root.of(Book.text(book)))}
      <> UUp.members.write(fs, dirs, joint)
    : List<&2, P.Effect>}
