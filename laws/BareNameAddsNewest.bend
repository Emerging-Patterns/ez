# `ez add <name>`, with no version, adds the newest version the hub has, as
# `cargo add` and `uv add` do. A word is read so when it is a hub package's
# name and nothing by that name is where ez runs; every other target goes on
# exactly as it was given, a file or directory of that name included.
#
# The version is the one the hub's answer gives as its latest. Whatever the
# hub answers, the add goes on only with a `<name>@<version>` bend reads as a
# hub package, and as if that had been typed, so what laws say of an add of a
# `<name>@<version>` holds of it. An answer with no such version refuses the
# add.
#
# In a workspace, a package the ledger here does not record, and another
# member does, takes the version recorded there, and the hub is not asked. One
# the ledger here records moves to the newest. A name that is a member's is
# refused, so a member is never taken for a stranger's package.
#
# A ledger that does not read asks the hub nothing, and neither does an add
# the ledger alone refuses (laws/DependencyNameChosen.bend).
#
# That the hub's latest is its newest is trusted in src/add/newest.bend.
#
# also rests on: laws/HubTargetRunsHubPlanner.bend,
# laws/TargetClassified.bend
import Base
import ezjson@1.5.0.0/main.bend as Json
import ezjson@1.5.0.0/src/value.bend as Value
import ../src/add/hub.bend as H
import ../src/add/newest.bend as N
import ../src/add/world.bend as A
import ../src/ez/target.bend as Tgt
import ../src/ledger/manifest.bend as M
import ../src/lock/world.bend as W

# whether a step goes on with a target that is not a hub package's
# `<name>@<version>`. Law vocabulary: ez never calls it.
def strays(st: N.Step) -> Bool:
  match st:
    case N.Go{target}:
      Bool.not(Tgt.aim.named(Tgt.aim(target)))
    case N.Ask{_asks}:
      False{}
    case N.Stop{_why}:
      False{}

# whether a step refuses. Law vocabulary too.
def stops(st: N.Step) -> Bool:
  match st:
    case N.Go{_target}:
      False{}
    case N.Ask{_asks}:
      False{}
    case N.Stop{_why}:
      True{}

# LAW: a word that can name no hub package goes on as it was given
law other_target_kept:
  for here: Bool
  for member: Bool
  for +pins: List<&2, M.Dep>
  for +w: A.World
  for n: {N.bare(A.target(w)) == False{} : Bool}
  {N.step(here, member, pins, w) == N.Go{A.target(w)} : N.Step}

# LAW: and so does the name of something that is where ez runs
law path_here_kept:
  for member: Bool
  for +pins: List<&2, M.Dep>
  for +w: A.World
  {N.step(True{}, member, pins, w) == N.Go{A.target(w)} : N.Step}

# LAW: a name no ledger of the workspace records is asked of the hub ez.toml
# names, and nothing else is
law newest_asked:
  for +pins: List<&2, M.Dep>
  for +w: A.World
  for +m: M.Manifest
  for n: {N.bare(A.target(w)) == True{} : Bool}
  for r: {A.read(w) == M.Good{m} : M.Read}
  for e: {H.early(w) == "" : String}
  for h: {N.held(pins, A.target(w)) == "" : String}
  {N.step(False{}, False{}, pins, w) == N.Ask{[W.Name{A.target(w), A.hub(w)}]} : N.Step}

# LAW: and so is one the ledger here records, whatever the workspace has
law recorded_moves:
  for +pins: List<&2, M.Dep>
  for +w: A.World
  for +m: M.Manifest
  for n: {N.bare(A.target(w)) == True{} : Bool}
  for r: {A.read(w) == M.Good{m} : M.Read}
  for e: {H.early(w) == "" : String}
  for o: {String.is_empty(N.held(A.deps(w), A.target(w))) == False{} : Bool}
  {N.step(False{}, False{}, pins, w) == N.Ask{[W.Name{A.target(w), A.hub(w)}]} : N.Step}

# LAW: one only another ledger of the workspace records takes the version it
# has there
law workspace_version_taken:
  for +pins: List<&2, M.Dep>
  for +w: A.World
  for +m: M.Manifest
  for n: {N.bare(A.target(w)) == True{} : Bool}
  for r: {A.read(w) == M.Good{m} : M.Read}
  for e: {H.early(w) == "" : String}
  for o: {N.held(A.deps(w), A.target(w)) == "" : String}
  for +h: {String.is_empty(N.held(pins, A.target(w))) == False{} : Bool}
  for v: {Tgt.aim.named(Tgt.aim(N.held(pins, A.target(w)))) == True{} : Bool}
  {N.step(False{}, False{}, pins, w) == N.Go{N.held(pins, A.target(w))} : N.Step}

# LAW: a member's name asks nothing and goes on with nothing
law member_refused:
  for +pins: List<&2, M.Dep>
  for +w: A.World
  for +m: M.Manifest
  for n: {N.bare(A.target(w)) == True{} : Bool}
  for r: {A.read(w) == M.Good{m} : M.Read}
  {stops(N.step(False{}, True{}, pins, w)) == True{} : Bool}

# LAW: the version is the one the hub's answer gives as its latest, under the
# name asked for
law latest_taken:
  for +name: String
  for +hub: String
  for +val: Value.Json
  for +ver: String
  for +l: {Json.as_str(Json.get(Json.get(val, "latest"), "version")) == Some{ver} : Maybe<&2, String>}
  for v: {Tgt.aim.named(Tgt.aim(name ++ "@" ++ ver)) == True{} : Bool}
  {N.said(Some{val}, name, hub) == N.Go{name ++ "@" ++ ver} : N.Step}

# LAW: whatever the hub answered, an add goes on only with a hub package's
# `<name>@<version>`
law answer_never_strays:
  for +rs: List<&2, W.Reply>
  for +w: A.World
  {strays(N.next(rs, w)) == False{} : Bool}

# LAW: and goes on as if that had been typed: the target is what is left of
# the add to change, with the ref the workspace gives it
law aimed_only_retargets:
  for +w: A.World
  for +t: String
  {A.aimed(w, t, A.ref(w)) == A.World{A.Args{t, A.ref(w), A.entry.arg(w), A.rename(w), A.own(w)}, A.here(w),
    A.home(w), A.ledger(w), A.ignore(w), A.replies(w), A.hubs(w)} : A.World}

# LAW: the step that asks what the workspace says only of a name is the step
law step_when:
  for here: Bool
  for +member: Bool
  for +pins: List<&2, M.Dep>
  for +world: A.World
  {N.step.when(here, _m => member, _p => pins, world) == N.step(here, member, pins, world) : N.Step}
