# A `[tools.<name>]` that says `hub = "<name>@<version>"` is pinned by that
# hub name, as a dependency is, and ez.toml holds nothing else about it: the
# lock resolves the name to its hash, holds the package it names and every
# package that one reaches, and records under `[closures]` which packages
# those are. A build of the tool reads its closure alone, so it is the same
# build in every project that pins the tool. A name nothing resolves stops
# the lock, as an import's does; a tool that names neither a hub package nor
# a git repo is refused. A plain lock never moves the name; `ez lock
# --upgrade` does (laws/UpgradeMovesHubTool.bend).
#
# The lock's text is these closures (laws/LockRecordsItsPins.bend), and that
# text reads back as its tables, which is trusted in src/lock/lock.bend.
#
# also rests on: laws/LockHoldsEveryImport.bend,
# laws/HubNameResolvesToOneHash.bend
import Base
import ../src/toml/toml.bend as T
import ../src/ledger/manifest.bend as M
import ../src/share/pin.bend as Pin
import ../src/lock/lock.bend as L
import ../src/lock/world.bend as W
import ../src/lock/plan.bend as P
import ./LockHoldsEveryImport.bend as Held

# the packages recorded for a hub tool, by the name it is pinned by. Law
# vocabulary.
def closure(+led: M.Read, +js: List<&2, W.Judged>, +nv: String) -> List<&2, L.Pack>:
  +ns = P.table(led, js)
  P.walk.packs(P.reach.of(ns, js, L.name.find(ns, nv)))

# LAW: a tool's section that names no repo is pinned by the hub name it gives
law hub_tool_read:
  for +full: String
  for +pairs: List<&2, T.Kv>
  for no_git: {M.value(pairs, "git") == "" : String}
  {M.tool.source(M.tool_of(full, pairs)) == M.Hub{M.value(pairs, "hub")} : M.Source}

# LAW: such a pin has nothing for a plain lock to fill
law hub_tool_is_pinned:
  for name: String
  for entry: String
  for bin: String
  for +nv: String
  for named: {String.is_empty(nv) == False{} : Bool}
  {Pin.gap(M.Cli{name, entry, bin, M.Hub{nv}}) == "" : String}

# LAW: and a tool with no hub name and no repo is refused
law sourceless_tool_refused:
  for +name: String
  for entry: String
  for bin: String
  {Pin.gap(M.Cli{name, entry, bin, M.Hub{""}}) == "ez: tools." ++ name ++ " names no hub and no git" : String}

# LAW: a lock that is made holds the package of every hub tool
law hub_tool_in_lock:
  for +text: String
  for +led: M.Read
  for +stop: String
  for +fs: List<&2, W.Source>
  for +js: List<&2, W.Judged>
  for made: {P.Doc{text} == P.decide(W.Inputs{led, stop, W.Listed{fs}, js}) : P.Doc}
  for +nv: String
  for pinned: {L.seen.holds(L.ledger.tools(led), nv) == True{} : Bool}
  for resolved: {False{} == String.is_empty(L.name.find(P.table(led, js), nv)) : Bool}
  {L.has(Held.held(led, fs, js), L.name.find(P.table(led, js), nv)) == True{} : Bool}

# LAW: the closure recorded for a hub tool holds the tool's package
law closure_holds_tool:
  for +text: String
  for +led: M.Read
  for +stop: String
  for +listing: W.Listing
  for +js: List<&2, W.Judged>
  for made: {P.Doc{text} == P.decide(W.Inputs{led, stop, listing, js}) : P.Doc}
  for +nv: String
  for pinned: {L.seen.holds(L.ledger.tools(led), nv) == True{} : Bool}
  {L.has(closure(led, js, nv), L.name.find(P.table(led, js), nv)) == True{} : Bool}

# LAW: and every package a package of it imports
law closure_holds_imports:
  for +text: String
  for +led: M.Read
  for +stop: String
  for +listing: W.Listing
  for +js: List<&2, W.Judged>
  for made: {P.Doc{text} == P.decide(W.Inputs{led, stop, listing, js}) : P.Doc}
  for +nv: String
  for pinned: {L.seen.holds(L.ledger.tools(led), nv) == True{} : Bool}
  for +pack: String
  for in_closure: {L.has(closure(led, js, nv), pack) == True{} : Bool}
  for +hash: String
  for imports: {L.seen.holds(Held.imported(P.table(led, js), js, pack), hash) == True{} : Bool}
  {L.has(closure(led, js, nv), hash) == True{} : Bool}

# LAW: and no package the lock does not hold
law closure_in_lock:
  for +text: String
  for +led: M.Read
  for +stop: String
  for +fs: List<&2, W.Source>
  for +js: List<&2, W.Judged>
  for +made: {P.Doc{text} == P.decide(W.Inputs{led, stop, W.Listed{fs}, js}) : P.Doc}
  for +nv: String
  for pinned: {L.seen.holds(L.ledger.tools(led), nv) == True{} : Bool}
  for resolved: {False{} == String.is_empty(L.name.find(P.table(led, js), nv)) : Bool}
  for +hash: String
  for in_closure: {L.has(closure(led, js, nv), hash) == True{} : Bool}
  {L.has(Held.held(led, fs, js), hash) == True{} : Bool}
