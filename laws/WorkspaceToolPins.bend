# `ez tool run`, `install`, `upgrade` and `sync` read the same pins and the
# same lock from every directory of a workspace that is its root or a member.
# The pins are those of the root's ledger and of every member's, each name
# once, the root's declaration before a member's, and the lock is the root's.
# So a name pinned in any of them is that pin from any of them, and a sync
# installs the same tools. The command is not run again at the root: what it
# reads does not turn on which member it was given in. A project of its own
# reads its own ez.toml and ez.lock.toml.
#
# Only the declarations a command asks about can refuse it: a run, install or
# upgrade asks about those of its target, so a target no ledger pins is never
# refused over another tool's pins, and a sync asks about all. Two that differ
# are refused, naming the ledger of each, and one edited since the lock was
# made is refused, naming its ledger.
#
# That the files are read from where this says, and that the program is
# started where the command was given, are trusted (ws/run.bend,
# tool/run.bend). How the planner reads the joined ledger's text back is
# laws/WrittenLedgerReadsBack.bend.
#
# also rests on: laws/WorkspaceRootFound.bend, laws/WorkspaceMembersChosen.bend,
# laws/WorkspaceLocksOnce.bend, laws/WrittenLedgerReadsBack.bend
import Base
import ../src/pkg/path.bend as Path
import ../src/ledger/manifest.bend as M
import ../src/ledger/render.bend as Rend
import ../src/lock/book.bend as Book
import ../src/ws/workspace.bend as WWorkspace
import ../src/ws/root.bend as RRoot
import ../src/ws/joint.bend as J
import ../src/ws/tools.bend as Tools

# LAW: a project of its own reads the files beside the command
law tools_mine:
  for top: String
  {Tools.at(top, RRoot.Alone{}) == Tools.Mine{} : Tools.At}

# LAW: in a workspace, at its root or in any member, they are read under the
# root
law tools_under_root:
  for +top: String
  for +root: List<&2, String>
  for rel: List<&2, String>
  {Tools.at(top, RRoot.Within{root, rel}) == Tools.Under{Path.join(top, WWorkspace.segs.text(root))} : Tools.At}

# LAW: a search for the root that was refused reads nothing, saying why
law tools_nowhere:
  for top: String
  for +why: String
  {Tools.at(top, RRoot.Broken{why}) == Tools.Nowhere{why} : Tools.At}

# LAW: a project's own two files go on as they were read, whatever is asked
law tools_own_files:
  for want: Maybe<&2, String>
  for +toml: Maybe<&2, String>
  for +lock: Maybe<&2, String>
  {Tools.read(want, Tools.Own{toml, lock}) == Tools.Read{toml, lock} : Tools.Read}

# LAW: files that could not be read stop the command, saying why
law tools_unreadable:
  for want: Maybe<&2, String>
  for +why: String
  {Tools.read(want, Tools.Unreadable{why}) == Tools.Stop{why} : Tools.Read}

# LAW: a workspace whose root and members were read is joined: every member's
# ledger the root's `[workspace]` table claims, after the root's
law tools_reads_members:
  for +want: Maybe<&2, String>
  for +toml: String
  for +lock: Maybe<&2, String>
  for +fs: List<&2, J.Found>
  for +spec: WWorkspace.Spec
  for +own: Bool
  for +dirs: List<&2, List<&2, String>>
  for +root: M.Manifest
  for +ms: List<&2, J.Member>
  for table: {WWorkspace.spec.of(toml) == WWorkspace.Root{spec} : WWorkspace.Read}
  for members: {WWorkspace.members(spec, WWorkspace.root.of(toml), J.ledgers(fs))
    == WWorkspace.Members{own, dirs} : WWorkspace.Members}
  for parsed: {Book.asked(Book.Book{toml, "", Tools.pins(lock)}) == M.Good{root} : M.Read}
  for read: {J.read.all(fs, dirs) == J.Read{ms} : J.Read}
  {Tools.read(want, Tools.Rooted{toml, lock, fs}) == Tools.join(want, root, ms, lock) : Tools.Read}

# LAW: when the declarations asked about agree and none was edited, the
# planner reads the joined pins, with the root's lock
law tools_joined:
  for +want: Maybe<&2, String>
  for +root: M.Manifest
  for +ms: List<&2, J.Member>
  for +lock: Maybe<&2, String>
  for agree: {J.tools.agree(Tools.asked(want, J.all.tools(root, ms))) == True{} : Bool}
  for kept: {Tools.edited(Tools.asked(want, J.all.tools(root, ms)), Tools.recorded(lock))
    == None{} : Maybe<&2, M.Cli>}
  {Tools.join(want, root, ms, lock) == Tools.Read{Some{Rend.show(Tools.model(root, ms))}, lock} : Tools.Read}

# LAW: the joined pins hold, under every name, what the first ledger that
# declares it says, the root's first and then each member's
law tools_every_ledger:
  for +root: M.Manifest
  for +ms: List<&2, J.Member>
  for +name: String
  {M.tool.find(Tools.root.tools(Tools.model(root, ms)), name) == M.tool.find(J.all.tools(root, ms), name) : M.Cli}

# LAW: the joined ledger names the root's hub, which is where a
# `name@version` no ledger pins is asked for
law tools_root_hub:
  for +root: M.Manifest
  for +ms: List<&2, J.Member>
  {M.hub_of(M.Good{Tools.model(root, ms)}) == M.hub_of(M.Good{root}) : String}

# LAW: declarations of a name asked about that differ are refused, naming the
# ledger of each
law tools_differ_refused:
  for +want: Maybe<&2, String>
  for +root: M.Manifest
  for +ms: List<&2, J.Member>
  for +lock: Maybe<&2, String>
  for differ: {J.tools.agree(Tools.asked(want, J.all.tools(root, ms))) == False{} : Bool}
  {Tools.join(want, root, ms, lock)
    == Tools.Stop{Tools.differs(root, ms, Tools.asked(want, J.all.tools(root, ms)))} : Tools.Read}

# LAW: a sync asks about every declaration
law tools_sync_asks_all:
  for +ts: List<&2, M.Cli>
  {Tools.asked(None{}, ts) == ts : List<&2, M.Cli>}

# LAW: a target asks about no declaration when there is none
law tools_asks_none:
  for +name: String
  {Tools.asked(Some{name}, []) == [] : List<&2, M.Cli>}

# LAW: it asks about a declaration of its name
law tools_asks_named:
  for +name: String
  for +hd: M.Cli
  for +tl: List<&2, M.Cli>
  for same: {String.eq(M.tool.name(hd), name) == True{} : Bool}
  {Tools.asked(Some{name}, hd <> tl) == hd <> Tools.asked(Some{name}, tl) : List<&2, M.Cli>}

# LAW: and about no other's
law tools_asks_other:
  for +name: String
  for +hd: M.Cli
  for +tl: List<&2, M.Cli>
  for other: {String.eq(M.tool.name(hd), name) == False{} : Bool}
  {Tools.asked(Some{name}, hd <> tl) == Tools.asked(Some{name}, tl) : List<&2, M.Cli>}

# LAW: a target no ledger declares is refused over no pin
law tools_free_target:
  for +name: String
  for +root: M.Manifest
  for +ms: List<&2, J.Member>
  for +lock: Maybe<&2, String>
  for free: {Tools.asked(Some{name}, J.all.tools(root, ms)) == [] : List<&2, M.Cli>}
  {Tools.join(Some{name}, root, ms, lock)
    == Tools.Read{Some{Rend.show(Tools.model(root, ms))}, lock} : Tools.Read}

# LAW: a declaration was edited since the lock was made when the lock has a
# record of its name that is not the pin of what it asks
law tools_stale:
  for +pin: M.Cli
  for +recs: List<&2, M.Cli>
  for has: {String.is_empty(M.tool.name(M.tool.find(recs, M.tool.name(pin)))) == False{} : Bool}
  {Tools.stale(pin, recs) == Bool.not(Book.tool.held("", pin, M.tool.find(recs, M.tool.name(pin)))) : Bool}

# LAW: the first one edited is found
law tools_edited_first:
  for +hd: M.Cli
  for +tl: List<&2, M.Cli>
  for +recs: List<&2, M.Cli>
  for stale: {Tools.stale(hd, recs) == True{} : Bool}
  {Tools.edited(hd <> tl, recs) == Some{hd} : Maybe<&2, M.Cli>}

# LAW: and one that was not is passed by
law tools_edited_passes:
  for +hd: M.Cli
  for +tl: List<&2, M.Cli>
  for +recs: List<&2, M.Cli>
  for kept: {Tools.stale(hd, recs) == False{} : Bool}
  {Tools.edited(hd <> tl, recs) == Tools.edited(tl, recs) : Maybe<&2, M.Cli>}

# LAW: a declaration edited since the lock was made is refused, naming the
# ledger that holds it
law tools_edited_named:
  for +want: Maybe<&2, String>
  for +root: M.Manifest
  for +ms: List<&2, J.Member>
  for +lock: Maybe<&2, String>
  for +pin: M.Cli
  for agree: {J.tools.agree(Tools.asked(want, J.all.tools(root, ms))) == True{} : Bool}
  for edited: {Tools.edited(Tools.asked(want, J.all.tools(root, ms)), Tools.recorded(lock))
    == Some{pin} : Maybe<&2, M.Cli>}
  {Tools.join(want, root, ms, lock) == Tools.Stop{"ez: tools." ++ M.tool.name(pin) ++ " in "
    ++ Tools.holder(root, ms, pin) ++ " is not what ez.lock.toml pins; run ez lock"} : Tools.Read}

# LAW: the ledger named is the root's when the root declares it so
law tools_holder_root:
  for +root: M.Manifest
  for +ms: List<&2, J.Member>
  for +pin: M.Cli
  for has: {Tools.declares(Tools.root.tools(root), pin) == True{} : Bool}
  {Tools.holder(root, ms, pin) == "ez.toml" : String}

# LAW: else the first member's that does
law tools_holder_member:
  for +root: M.Manifest
  for +dir: List<&2, String>
  for +mm: M.Manifest
  for +ms: List<&2, J.Member>
  for +pin: M.Cli
  for not: {Tools.declares(Tools.root.tools(root), pin) == False{} : Bool}
  for has: {Tools.declares(J.members.tools([J.Member{dir, mm}]), pin) == True{} : Bool}
  {Tools.holder(root, J.Member{dir, mm} <> ms, pin) == Tools.ledger.at(dir) : String}

# LAW: a member that does not declare it is passed by
law tools_holder_passes:
  for +root: M.Manifest
  for +dir: List<&2, String>
  for +mm: M.Manifest
  for +ms: List<&2, J.Member>
  for +pin: M.Cli
  for not: {Tools.declares(J.members.tools([J.Member{dir, mm}]), pin) == False{} : Bool}
  {Tools.holder(root, J.Member{dir, mm} <> ms, pin) == Tools.holder(root, ms, pin) : String}
