# `ez lock --upgrade` moves a tool pinned by a hub name to the version the hub
# calls newest, and keeps the program it builds: its `entry` and `bin`.
#
# It moves the tools it would move as dependencies (`D3.followed`): every one
# recorded under its package's own name, or the one `--package` names. One
# under a name of its own is how a project keeps an older version, so a plain
# upgrade leaves it. As with a dependency (laws/UpgradeMovesHub.bend), the
# upgrade refuses when the hub does not say which version is newest or does
# not serve it as the package its hash names, and a refusal writes nothing
# (laws/RefusalWritesNothing.bend).
#
# ez.toml names a hub tool by its version alone. The lock written after the
# upgrade finds the hash and what the package needs to build
# (laws/HubToolLocked.bend). No import line names a tool.
#
# Trusted: the hub's `latest` is the newest version (src/hub/newest.bend).
#
# also rests on: laws/HubToolLocked.bend, laws/RefusalWritesNothing.bend,
# laws/UpgradeMovesHub.bend, laws/WrittenLedgerReadsBack.bend
import Base
import ../src/hub/newest.bend as New
import ../src/ledger/manifest.bend as M
import ../src/lock/plan.bend as P
import ../src/lock/up.bend as Up
import ../src/lock/world.bend as W
import ./defs/HubFollowed.bend as D3
import ./defs/LockInputs.bend as D1

# the tool a ledger names `name`
def tool.of(ledger: M.Read, +name: String) -> M.Cli:
  M.tool.find(M.tools_of(ledger), name)

# the tool ez.toml has under `name`
def tool.was(+world: W.World, +name: String) -> M.Cli:
  tool.of(W.parsed(W.ledger.of(world)), name)

# LAW: a hub tool the upgrade follows is, when it does not refuse, the same
# program at the version the hub calls newest
law upgrade_tool_newest:
  for +w: W.World
  for +n: String
  for +text: String
  for +nv: String
  for +hash: String
  for up: {W.args.upgrade(w) == True{} : Bool}
  for +fo: {D3.followed(W.args.only(w), n, M.tool.source(tool.was(w, n))) == True{} : Bool}
  for +said: {D3.answered(w, D1.hub.version(M.tool.source(tool.was(w, n)))) == Up.Said{text} : Up.Said}
  for +newest: {New.latest(text) == New.Latest{nv, hash} : New.Latest}
  for ok: {P.refuses(w) == False{} : Bool}
  {tool.of(P.ledger.next(w), n)
    == M.Cli{n, M.tool.entry(tool.was(w, n)), M.tool.bin(tool.was(w, n)), M.Hub{nv}} : M.Cli}

# LAW: whatever keeps the upgrade from finding the newest version of one it
# follows makes it refuse
law upgrade_tool_refuses:
  for +w: W.World
  for +n: String
  for +why: String
  for up: {W.args.upgrade(w) == True{} : Bool}
  for +fo: {D3.followed(W.args.only(w), n, M.tool.source(tool.was(w, n))) == True{} : Bool}
  for +no: {Up.newer(D1.ups(w), M.hub_of(W.parsed(W.ledger.of(w))), D1.hub.version(M.tool.source(tool.was(w, n))))
    == Up.NewNo{why} : Up.Newer}
  {P.refuses(w) == True{} : Bool}

# LAW: a hub tool it does not follow is the one ez.toml had, whatever the hub
# said
law upgrade_tool_stays:
  for +w: W.World
  for +n: String
  for up: {W.args.upgrade(w) == True{} : Bool}
  for +hub: {M.source.is_git(M.tool.source(tool.was(w, n))) == False{} : Bool}
  for +named: {String.is_empty(M.source.nv(M.tool.source(tool.was(w, n)))) == False{} : Bool}
  for +no: {D3.followed(W.args.only(w), n, M.tool.source(tool.was(w, n))) == False{} : Bool}
  {tool.of(P.ledger.next(w), n) == tool.was(w, n) : M.Cli}
