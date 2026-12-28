# `ez lock --upgrade` moves a hub dependency to the version the hub calls
# newest, in ez.toml and in every import line that named the old one, and
# moves no other hub dependency.
#
# Which ones it moves: every one recorded under its package's own name, or
# the one `--package` names, whatever it is recorded under (`followed`). One
# recorded under a name of its own is how a project keeps an older version of
# a package (laws/DependencyNameChosen.bend), so a plain upgrade leaves it;
# one with no `<name>@<version>` is pinned by its hash and stays; and so does
# a workspace member, which is the committed tree.
#
# When the hub does not say which version is newest, or does not serve it as
# the package its hash names, the upgrade refuses, and a refusal writes
# nothing (laws/RefusalWritesNothing.bend). It refuses too when a line would
# stop naming a version that an entry it leaves is still at, since that entry
# would then be in the ledger with nothing importing it.
#
# The laws are over `P.ledger.next`, the model the upgrade renders into
# ez.toml, and hold of the file's bytes because those read back as that model
# (laws/WrittenLedgerReadsBack.bend). The moves of import lines are `D2.swaps`,
# and laws/UpgradeRewritesImports.bend says what a line names after them.
# Trusted: the hub's `latest` is the newest version (src/hub/newest.bend).
#
# A tool a hub name pins is left where it is.
#
# also rests on: laws/RefusalWritesNothing.bend,
# laws/UpgradeRewritesImports.bend, laws/WrittenLedgerReadsBack.bend
import Base
import ../src/ez/named.bend as Named
import ../src/hub/newest.bend as New
import ../src/ledger/manifest.bend as M
import ../src/ledger/upgrade.bend as U
import ../src/lock/lock.bend as L
import ../src/lock/plan.bend as P
import ../src/lock/up.bend as Up
import ../src/lock/world.bend as W
import ../src/pkg/pkg.bend as K
import ./defs/LockInputs.bend as D1
import ./defs/WorldAfterLock.bend as D2

# whether an upgrade given `--package only`, "" for a plain one, looks for a
# newer version of the entry named `name`, whose source is `src`
def followed(+only: String, +name: String, +src: M.Source) -> Bool:
  Bool.and(Bool.and(U.chosen(only, name), Bool.not(String.is_empty(D1.hub.version(src)))),
    Bool.or(Bool.not(String.is_empty(only)), String.eq(name, Named.hub.part(D1.hub.version(src)))))

# what the hub answered about the versions of the package `<name>@<version>`
def answered(+w: W.World, +nv: String) -> Up.Said:
  Up.text.said(D1.ups(w), Up.HubName{M.hub_of(W.parsed(W.ledger.of(w))), Named.hub.part(nv)})

# whether the import lines that name `old` name `new` after these moves
def moves(ss: List<&2, U.Swap>, +old: String, +new: String) -> Bool:
  match ss:
    case []:
      False{}
    case U.Swap{o, n} <> t:
      +rest = moves(t, old, new)
      Bool.or(Bool.and(String.eq(o, old), String.eq(n, new)), rest)

# LAW: a hub dependency the upgrade follows is, when it does not refuse, at
# the version the hub calls newest
law upgrade_hub_newest:
  for +w: W.World
  for +n: String
  for +text: String
  for +nv: String
  for +hash: String
  for up: {W.args.upgrade(w) == True{} : Bool}
  for +fo: {followed(W.args.only(w), n, D1.pin(w, n)) == True{} : Bool}
  for +said: {answered(w, D1.hub.version(D1.pin(w, n))) == Up.Said{text} : Up.Said}
  for +newest: {New.latest(text) == New.Latest{nv, hash} : New.Latest}
  for ok: {P.refuses(w) == False{} : Bool}
  {D1.hub.version(M.source.dep(M.dep(P.ledger.next(w), n))) == nv : String}

# LAW: and when that is another version than it was at, at its hash
law upgrade_hub_hash:
  for +w: W.World
  for +n: String
  for +text: String
  for +nv: String
  for +hash: String
  for up: {W.args.upgrade(w) == True{} : Bool}
  for +fo: {followed(W.args.only(w), n, D1.pin(w, n)) == True{} : Bool}
  for +said: {answered(w, D1.hub.version(D1.pin(w, n))) == Up.Said{text} : Up.Said}
  for +newest: {New.latest(text) == New.Latest{nv, hash} : New.Latest}
  for +other: {String.eq(nv, D1.hub.version(D1.pin(w, n))) == False{} : Bool}
  for ok: {P.refuses(w) == False{} : Bool}
  {M.dep.hash(M.dep(P.ledger.next(w), n)) == hash : String}

# LAW: and the import lines that named the version it was at name that one
law upgrade_hub_moves_version:
  for +w: W.World
  for +n: String
  for +text: String
  for +nv: String
  for +hash: String
  for up: {W.args.upgrade(w) == True{} : Bool}
  for +fo: {followed(W.args.only(w), n, D1.pin(w, n)) == True{} : Bool}
  for +said: {answered(w, D1.hub.version(D1.pin(w, n))) == Up.Said{text} : Up.Said}
  for +newest: {New.latest(text) == New.Latest{nv, hash} : New.Latest}
  for +other: {String.eq(nv, D1.hub.version(D1.pin(w, n))) == False{} : Bool}
  for ok: {P.refuses(w) == False{} : Bool}
  {moves(D2.swaps(w), D1.hub.version(D1.pin(w, n)), nv) == True{} : Bool}

# LAW: and those that named its hash name the new one's
law upgrade_hub_moves_hash:
  for +w: W.World
  for +n: String
  for +text: String
  for +nv: String
  for +hash: String
  for up: {W.args.upgrade(w) == True{} : Bool}
  for +fo: {followed(W.args.only(w), n, D1.pin(w, n)) == True{} : Bool}
  for +said: {answered(w, D1.hub.version(D1.pin(w, n))) == Up.Said{text} : Up.Said}
  for +newest: {New.latest(text) == New.Latest{nv, hash} : New.Latest}
  for +other: {String.eq(nv, D1.hub.version(D1.pin(w, n))) == False{} : Bool}
  for +pinned: {String.is_empty(M.dep.hash(W.dep(w, n))) == False{} : Bool}
  for ok: {P.refuses(w) == False{} : Bool}
  {moves(D2.swaps(w), M.dep.hash(W.dep(w, n)), hash) == True{} : Bool}

# LAW: whatever keeps the upgrade from finding the newest version of one it
# follows makes it refuse
law upgrade_hub_refuses:
  for +w: W.World
  for +n: String
  for +why: String
  for up: {W.args.upgrade(w) == True{} : Bool}
  for +fo: {followed(W.args.only(w), n, D1.pin(w, n)) == True{} : Bool}
  for +no: {Up.newer(D1.ups(w), M.hub_of(W.parsed(W.ledger.of(w))), D1.hub.version(D1.pin(w, n))) == Up.NewNo{why}
    : Up.Newer}
  {P.refuses(w) == True{} : Bool}

# LAW: and an answer that names no version of the package, or no hash, does:
# the upgrade never moves a dependency to another package
law newest_is_named:
  for +rs: List<&2, Up.Reply>
  for +hub: String
  for +was: String
  for +text: String
  for +nv: String
  for +hash: String
  for +said: {Up.text.said(rs, Up.HubName{hub, Named.hub.part(was)}) == Up.Said{text} : Up.Said}
  for +newest: {New.latest(text) == New.Latest{nv, hash} : New.Latest}
  for +other: {String.eq(nv, was) == False{} : Bool}
  for +bad: {Bool.and(String.eq(Named.hub.part(nv), Named.hub.part(was)), Bool.and(K.name.ok(nv), L.hash.ok(hash)))
    == False{} : Bool}
  {Up.newer(rs, hub, was)
    == Up.NewNo{"ez: the hub at " ++ hub ++ " did not say which version of " ++ Named.hub.part(was) ++ " is the newest"}
    : Up.Newer}

# LAW: one it does not follow, a hub package or a workspace member, is the
# one the ledger had, whatever the hub said
law upgrade_hub_stays:
  for +w: W.World
  for +n: String
  for up: {W.args.upgrade(w) == True{} : Bool}
  for +hub: {M.source.is_git(D1.pin(w, n)) == False{} : Bool}
  for +no: {followed(W.args.only(w), n, D1.pin(w, n)) == False{} : Bool}
  {M.dep(P.ledger.next(w), n) == W.dep(w, n) : M.Dep}

# LAW: an upgrade that moves something, and does not refuse, leaves no
# dependency at a hub version its import lines stop naming
law upgrade_leaves_none_behind:
  for +w: W.World
  for +n: String
  for up: {W.args.upgrade(w) == True{} : Bool}
  for +moved: {Up.next.moved(D1.next.of(w)) == True{} : Bool}
  for ok: {P.refuses(w) == False{} : Bool}
  for +named: {String.is_empty(D1.hub.version(M.source.dep(M.dep(P.ledger.next(w), n)))) == False{} : Bool}
  {D2.olds.miss(D2.swaps(w), D1.hub.version(M.source.dep(M.dep(P.ledger.next(w), n)))) == True{} : Bool}

# LAW: a tool never moves so. One ez.toml pins by a hub name is, in the ledger the
# upgrade leaves, the tool ez.toml has, whatever `--package` named and
# whatever the remote said.
law upgrade_holds_hub_tool:
  for +w: W.World
  for up: {W.args.upgrade(w) == True{} : Bool}
  for +n: String
  for +nv: String
  for hub: {M.tool.source(M.tool.find(M.tools_of(W.parsed(W.ledger.of(w))), n)) == M.Hub{nv} : M.Source}
  for named: {String.is_empty(nv) == False{} : Bool}
  {M.tool.find(M.tools_of(P.ledger.next(w)), n) == M.tool.find(M.tools_of(W.parsed(W.ledger.of(w))), n) : M.Cli}
