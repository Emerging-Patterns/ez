# add/newest: `ez add <name>`, a hub package with no version given
# (laws/BareNameAddsNewest.bend). It picks the version, and the add goes on
# as `ez add <name>@<version>` does (add/hub.bend).
#
# A word is read so only when it is a hub package's name (`K.name.part`) and
# nothing by that name is where ez runs: a file or directory there is the
# path the word has always been. In a workspace, a package the ledger here
# does not have yet takes the version the workspace has, as a git source
# takes its pin (laws/WorkspaceOnePinPerSource.bend). Otherwise the version
# is the hub's newest (hub/newest.bend).
#
# A member of the workspace is not looked for on the hub: a section names it,
# `workspace = true`, and the add says so.
import Base
import ezjson@1.5.0.0/main.bend as Json
import ezjson@1.5.0.0/src/value.bend as Value
import ../ez/named.bend as Named
import ../ez/target.bend as Tgt
import ../hub/newest.bend as New
import ../ledger/manifest.bend as M
import ../lock/world.bend as W
import ../pkg/pkg.bend as K
import ./hub.bend as H
import ./world.bend as A

# what the add does next: goes on with this target, asks the hub which
# version is the newest, or refuses
type Step is Data:
  Go{target: String}
  Ask{asks: List<&2, W.Ask>}
  Stop{why: String}

# this source's `<name>@<version>` when it is a hub package of this name, else
# the rest's
def held.src(src: M.Source, +name: String, rest: String) -> String:
  match src:
    case M.Hub{+nv}:
      Bool.pick(String, String.eq(Named.hub.part(nv), name), nv, rest)
    case M.Git{_u, _rev, _tag, _root, _nar, _vend}:
      rest
    case M.Member{_path, _named}:
      rest

# the first hub package of this name some dependencies record, as
# `<name>@<version>`, "" when none does
def held(ds: List<&2, M.Dep>, +name: String) -> String:
  match ds:
    case []:
      ""
    case h <> t:
      M.Dep{_n, _h, _e, src} = h
      held.src(src, name, held(t, name))

# a target the add goes on with, once bend is known to read it as a hub
# package's `<name>@<version>`
def go(named: Bool, +nv: String, +why: String) -> Step:
  match named:
    case True{}:
      Go{nv}
    case False{}:
      Stop{why}

# the hub's answer, read as JSON
def said(got: Maybe<&2, Value.Json>, +name: String, +hub: String) -> Step:
  match got:
    case None{}:
      Stop{"ez: the hub at " ++ hub ++ " did not say which versions " ++ name ++ " has"}
    case Some{val}:
      +nv = name ++ "@" ++ New.version(val)
      go(Tgt.aim.named(Tgt.aim(nv)), nv,
        "ez: the hub at " ++ hub ++ " did not say which version of " ++ name ++ " is the newest")

# what the add does with the hub's answer
def heard(answer: W.Answer, +name: String, +hub: String) -> Step:
  match answer:
    case W.Said{text}:
      said(Json.parse(text), name, hub)
    case W.Miss{+why}:
      Stop{"ez: there is no " ++ name ++ " here, and the hub at " ++ hub ++
        " has no package of that name (" ++ H.unsaid(String.starts_with(why, "ez: "), why) ++ ")"}
    case _:
      Stop{"ez: " ++ name ++ " was not answered with its versions"}

# whether a word can name a hub package, its version left out
def bare(+target: String) -> Bool:
  K.name.part(target)

# the version: the one the workspace has, `nv`, when the ledger here has none
# of its own, else the hub's newest
def step.version(ask: Bool, +nv: String, +world: A.World) -> Step:
  match ask:
    case True{}:
      Ask{[W.Name{A.target(world), A.hub(world)}]}
    case False{}:
      go(Tgt.aim.named(Tgt.aim(nv)), nv,
        "ez: an ez.toml in this workspace has " ++ nv ++ ", which is no <name>@<version>")

# a hub package, once the ledger is known to take it and it is no member of
# the workspace
def step.member(member: Bool, +pins: List<&2, M.Dep>, +world: A.World) -> Step:
  match member:
    case True{}:
      +name = A.target(world)
      Stop{"ez: " ++ name ++ " is a member of this workspace; to depend on it, write " ++
        "`workspace = true` under [deps." ++ name ++ "] in ez.toml and run `ez lock`"}
    case False{}:
      +name = A.target(world)
      +nv = held(pins, name)
      step.version(Bool.or(String.is_empty(nv),
        Bool.not(String.is_empty(held(A.deps(world), name)))), nv, world)

# a refusal the ledger alone decides comes before any question
def step.early(ok: Bool, +why: String, member: Bool, +pins: List<&2, M.Dep>, +world: A.World) -> Step:
  match ok:
    case True{}:
      step.member(member, pins, world)
    case False{}:
      Stop{why}

# a ledger that does not read asks nothing, and the add refuses it
def step.read(read: M.Read, member: Bool, +pins: List<&2, M.Dep>, +world: A.World) -> Step:
  match read:
    case M.Bad{_why}:
      Go{A.target(world)}
    case M.Good{_m}:
      +why = H.early(world)
      step.early(String.is_empty(why), why, member, pins, world)

# the add's first step, once its target is known to be a bare name or not
def step.at(name: Bool, member: Bool, +pins: List<&2, M.Dep>, +world: A.World) -> Step:
  match name:
    case True{}:
      step.read(A.read(world), member, pins, world)
    case False{}:
      Go{A.target(world)}

# the add's first step: `here` is whether anything by the target's name is
# where ez runs, `member` whether it names a member of the workspace, and
# `pins` every dependency of the workspace, none in a project of its own
def step(here: Bool, member: Bool, +pins: List<&2, M.Dep>, +world: A.World) -> Step:
  step.at(Bool.and(bare(A.target(world)), Bool.not(here)), member, pins, world)

# the step of a name that is one, or the target as it is, with what the
# workspace says read only when it is
def step.on(name: Bool, member: Unit -> Bool, pins: Unit -> List<&2, M.Dep>, +world: A.World) -> Step:
  match name:
    case True{}:
      step.read(A.read(world), member(Unit{}), pins(Unit{}), world)
    case False{}:
      Go{A.target(world)}

# `step`, asking what the workspace says only of a name
# (laws/BareNameAddsNewest.bend): `member` and `pins` walk every member
def step.when(here: Bool, member: Unit -> Bool, pins: Unit -> List<&2, M.Dep>, +world: A.World) -> Step:
  step.on(Bool.and(bare(A.target(world)), Bool.not(here)), member, pins, world)

# what the add does with the answer to its question, if it came
def next.of(got: Maybe<&2, W.Answer>, +name: String, +hub: String) -> Step:
  match got:
    case None{}:
      Stop{"ez: the hub was never asked which versions " ++ name ++ " has"}
    case Some{answer}:
      heard(answer, name, hub)

# the step after the hub has answered, from every answer in
def next(rs: List<&2, W.Reply>, +world: A.World) -> Step:
  +name = A.target(world)
  next.of(H.heard(rs, name), name, A.hub(world))
