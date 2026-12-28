# The lock records every dependency and every tool of the ledger it was made
# from, in the ledger's order, whether or not a `.bend` file imports it: a
# `[deps.<name>]` table with the hash, the source and the entry the ledger
# pins, and a `[tools.<name>]` table with a tool's. A workspace member has no
# table, since its package is the committed tree. `vendor` is not recorded:
# it says what to commit, and is no part of what a dependency resolved to.
# So the text of every lock ez makes is the names it resolved, the packages
# it walked, which of them each hub tool is built from
# (laws/HubToolLocked.bend), and the pins of its ledger, and nothing else
# (`lock_text`).
#
# In a workspace the ledger is the joint one, so one lock at the root records
# every member's dependencies, with a repo's path as the root reads it.
import Base
import ../src/toml/toml.bend as T
import ../src/ledger/manifest.bend as M
import ../src/lock/lock.bend as L
import ../src/lock/world.bend as W
import ../src/lock/plan.bend as P

# the names a lock records: every one the project's files or a package walked
# imports, and every one a tool is pinned by, with the hash the table gives
# it. Law vocabulary.
def names.of(
  +led: M.Read,
  listing: W.Listing,
  +js: List<&2, W.Judged>,
  +ps: List<&2, L.Pack>
) -> List<&2, L.Name>:
  L.name.pairs(P.table(led, js),
    List.append(&2, String, P.roots.named(P.listing.files(listing)), P.named.far(led, js, ps)))

# the packages a lock walked. Law vocabulary.
def packs.of(+led: M.Read, listing: W.Listing, +js: List<&2, W.Judged>) -> List<&2, L.Pack>:
  P.walk.packs(P.walk.of(led, listing, P.table(led, js), js))

# the closures a lock records: every hub tool of its ledger, with what the
# walk from the tool's package resolves. Law vocabulary.
def closures.of(+led: M.Read, +js: List<&2, W.Judged>) -> List<&2, L.Closure>:
  P.closures(P.reaches(P.table(led, js), js, L.ledger.tools(led)))

# LAW: a lock that is made is written from its ledger's pins, whole
law lock_text:
  for +text: String
  for +led: M.Read
  for +stop: String
  for +listing: W.Listing
  for +js: List<&2, W.Judged>
  for made: {P.Doc{text} == P.decide(W.Inputs{led, stop, listing, js}) : P.Doc}
  {text == L.render.names(names.of(led, listing, js, packs.of(led, listing, js)), closures.of(led, js), L.pins(led),
    M.hub_of(led), packs.of(led, listing, js)) : String}

# LAW: what a lock records is every dependency and tool of its ledger
law pins_are_ledgers:
  for name: String
  for entry: String
  for bin: String
  for hub: String
  for pubas: String
  for pubver: String
  for ds: List<&2, M.Dep>
  for ts: List<&2, M.Cli>
  {L.pins(M.Good{M.Manifest{name, entry, bin, hub, pubas, pubver, ds, ts}}) == L.Pins{ds, ts} : L.Pins}

# LAW: the dependencies' tables come first, then the tools'
law pins_in_order:
  for ds: List<&2, M.Dep>
  for ts: List<&2, M.Cli>
  {L.pin.sects(L.Pins{ds, ts}) == List.append(&2, T.Sect, L.dep.sects(ds), L.tool.sects(ts)) : List<&2, T.Sect>}

# LAW: a hub package has its table, ahead of those after it
law hub_recorded:
  for +name: String
  for +hash: String
  for +entry: String
  for +nv: String
  for tl: List<&2, M.Dep>
  {L.dep.sects(M.Dep{name, hash, entry, M.Hub{nv}} <> tl)
    == T.Sect{"deps." ++ name, L.dep.pairs(hash, entry, M.Hub{nv})} <> L.dep.sects(tl) : List<&2, T.Sect>}

# LAW: and so has a git package
law git_recorded:
  for +name: String
  for +hash: String
  for +entry: String
  for +url: String
  for +rev: String
  for +tag: String
  for +root: String
  for +nar: String
  for +vend: Bool
  for tl: List<&2, M.Dep>
  {L.dep.sects(M.Dep{name, hash, entry, M.Git{url, rev, tag, root, nar, vend}} <> tl)
    == T.Sect{"deps." ++ name, L.dep.pairs(hash, entry, M.Git{url, rev, tag, root, nar, vend})} <> L.dep.sects(tl)
    : List<&2, T.Sect>}

# LAW: a workspace member has none
law member_unrecorded:
  for name: String
  for hash: String
  for entry: String
  for path: String
  for nv: String
  for tl: List<&2, M.Dep>
  {L.dep.sects(M.Dep{name, hash, entry, M.Member{path, nv}} <> tl) == L.dep.sects(tl) : List<&2, T.Sect>}

# LAW: whether a package is vendored is not in its record
law vendor_unrecorded:
  for +hash: String
  for +entry: String
  for +url: String
  for +rev: String
  for +tag: String
  for +root: String
  for +nar: String
  for v1: Bool
  for v2: Bool
  {L.dep.pairs(hash, entry, M.Git{url, rev, tag, root, nar, v1})
    == L.dep.pairs(hash, entry, M.Git{url, rev, tag, root, nar, v2}) : List<&2, T.Kv>}
