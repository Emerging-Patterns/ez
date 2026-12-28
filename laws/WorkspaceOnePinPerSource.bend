# Across a workspace a git source, as the root reads it, has one pin: `ez
# lock` refuses, writing nothing, when two declarations of it record a
# different `rev` or `tag`. `ez add` in a workspace, of a source the workspace
# pins, takes with no ref the tag it is pinned at, or its commit when it has
# no tag. A ref that is given goes on as given, and when it names another
# commit the add moves the source in every ledger that records it, so there is
# still one pin (laws/WorkspaceAddMovesMembers.bend). An add given `--rename`
# moves only the commit that key records, so under a new key, when another
# records the source, the pins differ, and the add refuses as `ez lock` does. A hub package added by
# its `<name>@<version>` takes no ref. `ez lock --upgrade` at a workspace root
# is planned on the joint ledger, so it moves a source once for every ledger
# that records it; each such ledger's dependency or tool takes the new hash,
# entry, commit, tag, root and narHash and keeps its own source path and
# vendor bit, and a hub dependency takes the new version, hash and entry. It
# writes the lock the lock planner plans on the joint ledger, and refused it
# writes nothing.
#
# also rests on: laws/WorkspaceUpgradeRefusalWritesNothing.bend,
# laws/WorkspaceUpgradeWritesJointLock.bend,
# laws/WorkspaceAddMovesMembers.bend
import Base
import ../src/pkg/path.bend as Path
import ../src/ledger/manifest.bend as M
import ../src/lock/plan.bend as P
import ../src/lock/world.bend as W
import ../src/ez/target.bend as Tgt
import ../src/ws/joint.bend as J
import ../src/ws/up.bend as UUp
import ../src/ws/pin.bend as Pin
import ../src/ws/spread.bend as Sp
import ../src/ws/opened.bend as O
import ../src/ws/relock.bend as Rel
import ../src/ws/workspace.bend as WWorkspace
import ../src/lock/book.bend as Book

# LAW: and every git source, as the root reads it, is pinned at one commit
# and one tag across the workspace
law combine_needs_pins:
  for +root: M.Manifest
  for +ms: List<&2, J.Member>
  for +ev: {J.ok(root, ms) == True{} : Bool}
  {J.pins(J.all.deps(root, ms)) == True{} : Bool}

# ---------------------------------------------------------------------------
# one pin per source (laws/WorkspaceOnePinPerSource.bend)

# LAW: for a project of its own, `ez lock` runs the plan the lock planner
# makes, plain or `--upgrade`, as it always has
law up_alone:
  for +world: W.World
  {UUp.plan(UUp.Alone{}, world) == P.plan(world) : P.Plan}

# LAW: and a plain lock at a workspace root runs it too, since it writes no
# ledger back, unless a committed line names the hash the lock being
# rewritten records for a member that has moved since
# (laws/HashedMemberMovesCascade.bend)
law up_plain:
  for +back: UUp.Back
  for +world: W.World
  for ev: {W.args.upgrade(world) == False{} : Bool}
  for es: {UUp.stale(back, world) == "" : String}
  {UUp.plan(back, world) == P.plan(world) : P.Plan}

# LAW: an upgrade moves a ledger's git dependency to the pin the joint ledger
# gives its name, its hash, entry, commit, tag, root and narHash, and keeps
# the source as that ledger records it, relative to its own directory, and its
# vendor bit
law pin_back:
  for +nn: String
  for hh: String
  for ee: String
  for +url: String
  for rev: String
  for tag: String
  for root: String
  for nar: String
  for +vend: Bool
  for +js: List<&2, M.Dep>
  for jn: String
  for +jh: String
  for +je: String
  for ju: String
  for +jr: String
  for +jt: String
  for +jo: String
  for +jnar: String
  for jv: Bool
  for ev: {M.find(js, nn) == M.Dep{jn, jh, je, M.Git{ju, jr, jt, jo, jnar, jv}} : M.Dep}
  {UUp.dep.back(M.Dep{nn, hh, ee, M.Git{url, rev, tag, root, nar, vend}}, js)
    == M.Dep{nn, jh, je, M.Git{url, jr, jt, jo, jnar, vend}} : M.Dep}

# LAW: and a hub dependency to the version the joint ledger gives its name,
# with that version's hash and entry
law hub_pin_back:
  for +nn: String
  for hh: String
  for ee: String
  for nv: String
  for +js: List<&2, M.Dep>
  for jn: String
  for +jh: String
  for +je: String
  for +jv: String
  for ev: {M.find(js, nn) == M.Dep{jn, jh, je, M.Hub{jv}} : M.Dep}
  {UUp.dep.back(M.Dep{nn, hh, ee, M.Hub{nv}}, js) == M.Dep{nn, jh, je, M.Hub{jv}} : M.Dep}

# LAW: and moves a tool's pin the same way, keeping what it builds
law tool_pin_back:
  for +nn: String
  for +ee: String
  for +bb: String
  for +url: String
  for rev: String
  for tag: String
  for root: String
  for nar: String
  for +vend: Bool
  for +ts: List<&2, M.Cli>
  for jn: String
  for je: String
  for jb: String
  for ju: String
  for +jr: String
  for +jt: String
  for +jo: String
  for +jnar: String
  for jv: Bool
  for ev: {M.tool.find(ts, nn) == M.Cli{jn, je, jb, M.Git{ju, jr, jt, jo, jnar, jv}} : M.Cli}
  {UUp.tool.back(M.Cli{nn, ee, bb, M.Git{url, rev, tag, root, nar, vend}}, ts)
    == M.Cli{nn, ee, bb, M.Git{url, jr, jt, jo, jnar, vend}} : M.Cli}

# LAW: `ez add` of a source no member records goes on with the ref it was
# given
law ref_unpinned:
  for nv: String
  for +ref: String
  {Pin.ref.at(M.Hub{nv}, ref) == ref : String}

# LAW: with no ref, of a source the workspace pins with a tag, it takes that
# tag
law ref_takes_tag:
  for ju: String
  for +rev: String
  for +ch: Char
  for +tt: String
  for jo: String
  for jn: String
  for jv: Bool
  {Pin.ref.at(M.Git{ju, rev, SCon{ch, tt}, jo, jn, jv}, "") == SCon{ch, tt} : String}

# LAW: and of one it pins by its commit alone, that commit
law ref_takes_rev:
  for ju: String
  for +rev: String
  for jo: String
  for jn: String
  for jv: Bool
  {Pin.ref.at(M.Git{ju, rev, "", jo, jn, jv}, "") == rev : String}

# LAW: a ref the workspace's pin is recorded by, its tag, goes on as given
law ref_keeps_pin:
  for ju: String
  for +rev: String
  for +ch: Char
  for +tt: String
  for jo: String
  for jn: String
  for jv: Bool
  {Pin.ref.at(M.Git{ju, rev, SCon{ch, tt}, jo, jn, jv}, SCon{ch, tt}) == SCon{ch, tt} : String}

# LAW: and any other ref goes on as given too, whatever the workspace pins the
# source at
law ref_moves_other:
  for src: M.Source
  for +rc: Char
  for +rt: String
  {Pin.ref.at(src, SCon{rc, rt}) == SCon{rc, rt} : String}

# LAW: and then every other entry the add moves for that source and entry
# file, in any ledger of the workspace, is pinned as the add pins it, so a
# member never adds a second commit of one source
law add_keeps_one_pin:
  for +dir: String
  for +olds: List<&2, String>
  for +key: String
  for +oh: String
  for +entry: String
  for +url: String
  for +rev: String
  for +tag: String
  for +root: String
  for +nar: String
  for +vend: Bool
  for +name: String
  for +nh: String
  for +nu: String
  for +nrev: String
  for +ntag: String
  for +nroot: String
  for +nnar: String
  for +nvend: Bool
  for +pick: {Sp.held(olds, rev) == True{} : Bool}
  for +same: {String.eq(Path.anchor(dir, url), nu) == True{} : Bool}
  {J.pin.same(J.source.at(dir, M.source.dep(Sp.change(dir,
    M.Dep{key, oh, entry, M.Git{url, rev, tag, root, nar, vend}}, Sp.Change{M.Dep{"", "", "", M.Hub{""}},
      Sp.Moving{olds, M.Dep{name, nh, entry, M.Git{nu, nrev, ntag, nroot, nnar, nvend}}}}))),
    M.Git{nu, nrev, ntag, nroot, nnar, nvend}) == True{} : Bool}

# LAW: a hub package added by its `<name>@<version>` has no ref to take
law ref_named_free:
  for +pins: List<&2, M.Dep>
  for +dir: String
  for +home: String
  for +target: String
  for +ref: String
  for ev: {Tgt.aim.named(Tgt.aim(target)) == True{} : Bool}
  {Pin.ref(pins, dir, home, target, ref) == ref : String}

# LAW: the pins an add's ref is taken from are the joint ledger's of the
# workspace it is in
law ref_from_workspace:
  for at: String
  for +rel: List<&2, String>
  for +book: Book.Book
  for +found: List<&2, J.Found>
  for +listing: W.Listing
  for lock: String
  for name: String
  for entry: String
  for bin: String
  for hub: String
  for pubas: String
  for pubver: String
  for +ds: List<&2, M.Dep>
  for ts: List<&2, M.Cli>
  for +home: String
  for +target: String
  for +ref: String
  for joint: {J.joint(book, found, J.files(listing))
    == J.Joint{M.Manifest{name, entry, bin, hub, pubas, pubver, ds, ts}} : J.Joint}
  {O.ref(Rel.Inside{Rel.Rooted{at, rel, book, found, listing, lock}}, home, target, ref)
    == Pin.ref(ds, WWorkspace.segs.text(rel), home, target, ref) : String}

# LAW: and in a project of its own the ref goes on as given
law ref_alone:
  for +home: String
  for +target: String
  for ref: String
  {O.ref(Rel.Own{}, home, target, ref) == ref : String}
