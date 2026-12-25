# ws/pin: the ref `ez add` in a workspace member takes
# (laws/WorkspaceOnePinPerSource.bend). A git source has one pin across a
# workspace, so a member adding a source another member already records
# takes that pin when it gives no ref: the tag it records, or its commit when
# it records none. A ref that is given goes on as it is, and when it names
# another commit the add moves the source in every member that records it
# (laws/WorkspaceAddMovesMembers.bend). A source no member records, and a hub
# package, take the ref as it was given.
import Base
import ../ledger/manifest.bend as M
import ../pkg/path.bend as P
import ../ez/target.bend as Tgt
import ../add/world.bend as A
import ./joint.bend as J

# the ref the workspace pins a source at: its tag, or its commit when it has
# no tag
def held(+rev: String, +tag: String) -> String:
  Bool.pick(String, String.is_empty(tag), rev, tag)

# a ref given, or the pin the workspace records for the source when none was
def ref.pinned(+rev: String, +tag: String, +ref: String) -> String:
  Bool.pick(String, String.is_empty(ref), held(rev, tag), ref)

# a ref given against what the workspace records for the source, if anything
def ref.at(src: M.Source, +ref: String) -> String:
  match src:
    case M.Hub{_nv}:
      ref
    case M.Git{_u, +rev, +tag, _o, _n, _v}:
      ref.pinned(rev, tag, ref)
    case M.Member{_p, _n}:
      ref

# a place's ref: a git source's against the workspace's pins, as the root
# reads the source from the member's directory, and anything else as given
def ref.place(place: Tgt.Place, +pins: List<&2, M.Dep>, +dir: String, +home: String, +ref: String) -> String:
  match place:
    case Tgt.Bad{_why}:
      ref
    case _:
      ref.at(J.pin.of(pins, P.anchor(dir, A.url.of(place, home))), ref)

# the ref `ez add <target> [ref]` in a member goes on with: `pins` is every
# dependency of the workspace's joint ledger and `dir` the member's directory
# from the root. A hub package, added by its `<name>@<version>`, has no ref.
def ref(+pins: List<&2, M.Dep>, +dir: String, +home: String, +target: String, +ref: String) -> String:
  Bool.pick(String, Tgt.aim.named(Tgt.aim(target)), ref,
    ref.place(Tgt.classify(target), pins, dir, home, ref))
