# A package's tree under BEND_LIB that has no manifest beside it is read by
# the files the lock records for its hash, and answers as the package exactly
# when those files pass every check a manifest beside them has to pass.
#
# ez writes a manifest beside every tree it lays. bend does not when it
# fetches a package itself, so such a tree used to be read as none at all:
# `ez doctor` said BEND_LIB lacked a package it had just counted there, and
# `ez lock` and `ez fetch` asked the hub for it again. The lock records each
# file and its sum, so it has what the manifest says. A `0x` name is the
# digest of the manifest, so a lock that records other files than the
# package's gives no manifest (`bare_named_by_manifest`), and a tree with a
# file missing or edited is none (`bare_answers_when_whole`).
#
# This guarantee is proved over the choice (`W.bare`). That `ez lock`, `ez
# fetch` and `ez doctor` put every tree with no manifest to it, with the
# project's lock and the texts under BEND_LIB of the files that lock records,
# is trusted in src/ez/app.bend. Internal behavior: it says when ez asks the
# hub, not what a lock holds.
import Base
import ../src/lock/lock.bend as L
import ../src/lock/world.bend as W
import ../src/hub/hub.bend as Web
import ./defs/LockInputs.bend as D1

# LAW: a tree with no manifest answers with the one the lock records exactly
# when its bytes pass the checks a package's bytes are put to
law bare_answers_when_whole:
  for +text: String
  for +hash: String
  for +ss: List<&2, String>
  {W.bare(text, hash, ss)
    == Bool.pick(Maybe<&2, String>, D1.passed(W.body(hash, W.recorded(text, hash), ss)),
      Some{W.recorded(text, hash)}, None{}) : Maybe<&2, String>}

# LAW: so a manifest it answers with is the one the package's name is the
# digest of, whatever the lock records
law bare_named_by_manifest:
  for +text: String
  for +hash: String
  for +ss: List<&2, String>
  for +manifest: String
  for +e: {W.bare(text, hash, ss) == Some{manifest} : Maybe<&2, String>}
  {Web.matches(L.want(hash), manifest) == True{} : Bool}

# LAW: and the tree is then judged as the same tree with that manifest beside
# it, which passes
law bare_passes:
  for +text: String
  for +hash: String
  for +ss: List<&2, String>
  for +manifest: String
  for +e: {W.bare(text, hash, ss) == Some{manifest} : Maybe<&2, String>}
  {D1.passed(W.body(hash, manifest, ss)) == True{} : Bool}
