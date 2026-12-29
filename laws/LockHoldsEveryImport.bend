# The lock `ez lock` writes holds every package its project needs: each one a
# committed source imports, by hash or by a name the lock resolves, the
# package of each hub tool ez.toml pins, and each one a package of the lock
# imports in its turn. So a build that has the lock's packages and no others
# finds every import, and `ez fetch` of a lock that was made leaves nothing
# for bend to look for.
#
# What a package imports is read from the texts its answer holds, which are
# checked against its hash when they are judged (laws/LockedHubTreeRead.bend).
# Every one of those texts is read: an import in any file's header, by hash
# (`package_hash_import_followed`) or by a name the lock resolves
# (`package_name_import_followed`), is among the packages the lock holds the
# package to import. A name nothing resolves refuses the lock rather than
# leaving its package out (`lock_resolves_names`). That a header gives the imports bend would load is
# laws/HeaderReadAsScanned.bend's, and trusted beyond it.
import Base
import ../src/pkg/pkg.bend as K
import ../src/ledger/manifest.bend as M
import ../src/lock/lock.bend as L
import ../src/lock/world.bend as W
import ../src/lock/plan.bend as P

# the packages a lock over these sources records. Law vocabulary.
def held(+led: M.Read, fs: List<&2, W.Source>, +js: List<&2, W.Judged>) -> List<&2, L.Pack>:
  P.walk.packs(P.walk.of(led, W.Listed{fs}, P.table(led, js), js))

# the packages one package imports, by hash and by the names a table
# resolves. Law vocabulary.
def imported(+ns: List<&2, L.Name>, +js: List<&2, W.Judged>, +hash: String) -> List<&2, String>:
  L.kids.in(ns, P.pack.srcs(P.look(js, hash)))

# LAW: a lock that is made holds every package the project needs itself: the
# ones its sources import and its hub tools
law lock_holds_roots:
  for +text: String
  for +led: M.Read
  for +stop: String
  for +fs: List<&2, W.Source>
  for +js: List<&2, W.Judged>
  for made: {P.Doc{text} == P.decide(W.Inputs{led, stop, W.Listed{fs}, js}) : P.Doc}
  for +hash: String
  for root: {L.seen.holds(P.queue(led, fs, P.table(led, js)), hash) == True{} : Bool}
  {L.has(held(led, fs, js), hash) == True{} : Bool}

# LAW: and every package a package it holds imports
law lock_holds_imports:
  for +text: String
  for +led: M.Read
  for +stop: String
  for +fs: List<&2, W.Source>
  for +js: List<&2, W.Judged>
  for made: {P.Doc{text} == P.decide(W.Inputs{led, stop, W.Listed{fs}, js}) : P.Doc}
  for +pack: String
  for in_lock: {L.has(held(led, fs, js), pack) == True{} : Bool}
  for +hash: String
  for imports: {L.seen.holds(imported(P.table(led, js), js, pack), hash) == True{} : Bool}
  {L.has(held(led, fs, js), hash) == True{} : Bool}

# LAW: a name nothing resolves is no way for an import to be left out: a lock
# that is made resolved every name a package it holds imports, so one it
# could not resolve refuses the lock
law lock_resolves_names:
  for +text: String
  for +led: M.Read
  for +stop: String
  for +fs: List<&2, W.Source>
  for +js: List<&2, W.Judged>
  for made: {P.Doc{text} == P.decide(W.Inputs{led, stop, W.Listed{fs}, js}) : P.Doc}
  for +pack: String
  for in_lock: {L.has(held(led, fs, js), pack) == True{} : Bool}
  for +nv: String
  for imports: {L.seen.holds(L.kids.named(P.pack.srcs(P.look(js, pack))), nv) == True{} : Bool}
  {String.is_empty(L.name.find(P.table(led, js), nv)) == False{} : Bool}

# LAW: what a package imports is read from every one of its files: a package
# imported by hash in the header of any of them is one it imports
law package_hash_import_followed:
  for +ns: List<&2, L.Name>
  for +before: List<&2, String>
  for +src: String
  for +after: List<&2, String>
  for +spec: String
  for there: {L.seen.holds(K.header(src), spec) == True{} : Bool}
  for hub: {K.is_hub(spec) == True{} : Bool}
  {L.seen.holds(L.kids.in(ns, List.append(&2, String, before, src <> after)), L.spec.hash(spec)) == True{}
    : Bool}

# LAW: and so is the package of a name imported in the header of any of them,
# when the lock resolves the name
law package_name_import_followed:
  for +ns: List<&2, L.Name>
  for +before: List<&2, String>
  for +src: String
  for +after: List<&2, String>
  for +spec: String
  for there: {L.seen.holds(K.header(src), spec) == True{} : Bool}
  for named: {String.is_empty(K.named.of(spec)) == False{} : Bool}
  for known: {String.is_empty(L.name.find(ns, K.named.of(spec))) == False{} : Bool}
  {L.seen.holds(L.kids.in(ns, List.append(&2, String, before, src <> after)),
    L.name.find(ns, K.named.of(spec))) == True{} : Bool}
