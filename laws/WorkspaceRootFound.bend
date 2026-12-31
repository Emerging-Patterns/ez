# A command run in a directory takes as its workspace root the nearest
# directory at or above it, up to the top of its git checkout, whose ledger is
# a workspace root that makes the directory a member, the root itself
# included. With none, the directory is a project of its own, as before.
#
# A `[workspace]` table that cannot be read, in the directory or above it and
# nearer than its root, is refused by every command that looks for the root,
# with the message the root gives, so a member is never taken for a project of
# its own. One thing spares a directory: when the table's `members` and
# `exclude` still read, and do not choose it, it is left out as before. An
# entry that names no directory, `./libs/a`, `libs/a/` or `libs/**`, leaves
# open whom it meant: a directory under what it does name, that no entry
# chooses, is refused with the reason `ez lock` gives for it. A
# ledger that does not parse has no table to read, so what counts is whether
# its text declares a workspace, by a `[workspace` header or a `workspace` key
# above every header. If it does, a command below it refuses; if not, it is
# passed by. Where ez runs, such a ledger is left to the command that reads it,
# which refuses its own ledger, and `ez doctor` reports it. `ez lock`, `ez fetch` and `ez doctor` act
# on the whole workspace from any member. `ez add`, `ez remove`, `ez check`,
# `ez build`, `ez run` and `ez publish` act on the member's own ledger and
# entry, with the root's BEND_LIB and lock.
#
# A command run in a directory finds its root by reading the ledger of each
# directory from there up to the top of the checkout, nearest first, and the
# first workspace root that claims the directory is its root.
import Base
import ../src/pkg/path.bend as Path
import ../src/ws/workspace.bend as WWorkspace
import ../src/ws/root.bend as RRoot
import ../src/ws/hop.bend as HHop
import ../src/ledger/manifest.bend as MM
import ./defs/DirectorySplits.bend as D1
import ./defs/LockInputs.bend as D2
import ./defs/WorldAfterLock.bend as D3

# ---------------------------------------------------------------------------
# finding the root (laws/WorkspaceRootFound.bend)

# every directory asked about after the first, nearest first. Law
# vocabulary: ez never calls it.
def asks.rest(here: List<&2, String>) -> List<&2, RRoot.Ask>:
  match here:
    case []:
      []
    case +hd <> +tl:
      List.append(&2, RRoot.Ask, RRoot.asks.under(hd, asks.rest(tl)), [RRoot.Ask{[], hd <> tl}])

# every directory asked about before the top of the checkout
def asks.init(here: List<&2, String>) -> List<&2, RRoot.Ask>:
  match here:
    case []:
      []
    case +hd <> +tl:
      RRoot.asks.under(hd, RRoot.asks(tl))

# LAW: the first directory asked about is where ez runs, as its own root
# would be
law asks_nearest:
  for +here: List<&2, String>
  {RRoot.asks(here) == RRoot.Ask{here, []} <> asks.rest(here) : List<&2, RRoot.Ask>}

# LAW: and the last is the top of the checkout, from which ez runs the whole
# path down
law asks_top:
  for +here: List<&2, String>
  {RRoot.asks(here) == List.append(&2, RRoot.Ask, asks.init(here), [RRoot.Ask{[], here}]) : List<&2, RRoot.Ask>}

# LAW: every directory asked about is above where ez runs, by the path it is
# asked with
law asks_split:
  for +here: List<&2, String>
  {D1.splits(RRoot.asks(here), here) == True{} : Bool}

# LAW: a directory with no ez.toml is passed by
law root_skips_none:
  for ds: List<&2, String>
  for rs: List<&2, String>
  for ups: List<&2, RRoot.Up>
  {RRoot.root.go(RRoot.Up{ds, rs, None{}} <> ups) == RRoot.root.go(ups) : RRoot.Found}

# LAW: and so is one whose ledger has no `[workspace]` table
law root_skips_lone:
  for +ds: List<&2, String>
  for +rs: List<&2, String>
  for +tt: String
  for +ups: List<&2, RRoot.Up>
  for ep: {WWorkspace.unparsed(tt) == "" : String}
  for ev: {WWorkspace.spec.of(tt) == WWorkspace.Lone{} : WWorkspace.Read}
  {RRoot.root.go(RRoot.Up{ds, rs, Some{tt}} <> ups) == RRoot.root.go(ups) : RRoot.Found}

# LAW: a `[workspace]` table that could not be read stops the search unless it
# leaves the directory out, so a command never takes a directory for a project
# of its own because the table above it was broken
law root_bad_refuses:
  for +ds: List<&2, String>
  for +rs: List<&2, String>
  for +tt: String
  for +ups: List<&2, RRoot.Up>
  for +why: String
  for ep: {WWorkspace.unparsed(tt) == "" : String}
  for ev: {WWorkspace.spec.of(tt) == WWorkspace.Bad{why} : WWorkspace.Read}
  for el: {RRoot.spared(WWorkspace.bare.of(tt), rs) == False{} : Bool}
  {RRoot.root.go(RRoot.Up{ds, rs, Some{tt}} <> ups) == RRoot.Broken{why} : RRoot.Found}

# LAW: nothing spares the directory whose own ledger it is
law root_never_spared:
  for bare: WWorkspace.Read
  {RRoot.spared(bare, []) == False{} : Bool}

# LAW: and members or an exclude that cannot be read spare no directory
law unread_members_spare_none:
  for why: String
  for rs: List<&2, String>
  {RRoot.spared(WWorkspace.Bad{why}, rs) == False{} : Bool}

# LAW: a table whose members and exclude read spares exactly the directories
# they do not choose and no bad entry could have meant
law read_members_spare:
  for +es: List<&2, WWorkspace.Entry>
  for +ex: List<&2, List<&2, String>>
  for +sh: List<&2, MM.Dep>
  for +rs: List<&2, String>
  {RRoot.spared(WWorkspace.Root{WWorkspace.Spec{es, ex, sh}}, rs)
    == Bool.and(Bool.not(RRoot.claims(WWorkspace.Spec{es, ex, sh}, rs)), WWorkspace.undoubted(WWorkspace.doubt(es, rs)))
    : Bool}

# LAW: a directory that is spared is passed by
law root_bad_passes_by:
  for +ds: List<&2, String>
  for +rs: List<&2, String>
  for +tt: String
  for +ups: List<&2, RRoot.Up>
  for +why: String
  for ep: {WWorkspace.unparsed(tt) == "" : String}
  for ev: {WWorkspace.spec.of(tt) == WWorkspace.Bad{why} : WWorkspace.Read}
  for el: {RRoot.spared(WWorkspace.bare.of(tt), rs) == True{} : Bool}
  {RRoot.root.go(RRoot.Up{ds, rs, Some{tt}} <> ups) == RRoot.root.go(ups) : RRoot.Found}

# LAW: the members and exclude a table is spared by are the ones a table that
# reads is read with
law bare_reads_members:
  for +tt: String
  for +es: List<&2, WWorkspace.Entry>
  for +ex: List<&2, List<&2, String>>
  for +sh: List<&2, MM.Dep>
  for ev: {WWorkspace.spec.of(tt) == WWorkspace.Root{WWorkspace.Spec{es, ex, sh}} : WWorkspace.Read}
  {WWorkspace.bare.of(tt) == WWorkspace.Root{WWorkspace.Spec{es, ex, []}} : WWorkspace.Read}

# LAW: a ledger above that does not parse and declares a workspace stops the
# search, saying which file and why
law root_unparsed_refuses:
  for +ds: List<&2, String>
  for +hd: String
  for +tl: List<&2, String>
  for +tt: String
  for +ups: List<&2, RRoot.Up>
  for +ch: Char
  for +more: String
  for ep: {WWorkspace.unparsed(tt) == SCon{ch, more} : String}
  for ed: {WWorkspace.declares(tt) == True{} : Bool}
  {RRoot.root.go(RRoot.Up{ds, hd <> tl, Some{tt}} <> ups) == RRoot.Broken{RRoot.unsure(ds, SCon{ch, more})}
    : RRoot.Found}

# LAW: where ez runs, such a ledger is left to the command that reads it
law root_unparsed_own:
  for +ds: List<&2, String>
  for +tt: String
  for +ups: List<&2, RRoot.Up>
  for +ch: Char
  for +more: String
  for ep: {WWorkspace.unparsed(tt) == SCon{ch, more} : String}
  for ed: {WWorkspace.declares(tt) == True{} : Bool}
  {RRoot.root.go(RRoot.Up{ds, [], Some{tt}} <> ups) == RRoot.Alone{} : RRoot.Found}

# LAW: and one that declares no workspace stops nothing
law root_unparsed_undeclared:
  for +ds: List<&2, String>
  for +rs: List<&2, String>
  for +tt: String
  for +ups: List<&2, RRoot.Up>
  for +ch: Char
  for +more: String
  for ep: {WWorkspace.unparsed(tt) == SCon{ch, more} : String}
  for ed: {WWorkspace.declares(tt) == False{} : Bool}
  {RRoot.root.go(RRoot.Up{ds, rs, Some{tt}} <> ups) == RRoot.root.go(ups) : RRoot.Found}

# LAW: a `[workspace` header declares a workspace, whatever came before it
law declares_header:
  for inside: Bool
  for rest: String
  for tl: List<&2, String>
  {WWorkspace.declares.from(("[workspace" ++ rest) <> tl, inside) == True{} : Bool}

# LAW: and so does a `workspace` key above every header
law declares_key:
  for rest: String
  for tl: List<&2, String>
  {WWorkspace.declares.from(("workspace" ++ rest) <> tl, False{}) == True{} : Bool}

# LAW: a `workspace` key inside a table, as a member writes to take a shared
# version, declares none
law declares_no_key_in_table:
  for rest: String
  {WWorkspace.declares.from([("workspace" ++ rest)], True{}) == False{} : Bool}

# LAW: a line after a table's header is inside that table
law declares_past_header:
  for +inside: Bool
  for +name: String
  for +tl: List<&2, String>
  for ev: {WWorkspace.declares.from(tl, True{}) == False{} : Bool}
  {WWorkspace.declares.from(("[deps." ++ name) <> tl, inside) == False{} : Bool}

# LAW: whatever a line is, the lines after it are read too
law declares_reads_on:
  for +inside: Bool
  for +hd: String
  for +tl: List<&2, String>
  for ev: {WWorkspace.declares.from(tl, Bool.or(inside, String.starts_with(WWorkspace.squeeze(hd), "["))) == True{}
    : Bool}
  {WWorkspace.declares.from(hd <> tl, inside) == True{} : Bool}

# LAW: a workspace root that claims where ez runs is its root, whatever is
# above it
law root_claims_it:
  for +ds: List<&2, String>
  for +rs: List<&2, String>
  for +tt: String
  for +ups: List<&2, RRoot.Up>
  for +spec: WWorkspace.Spec
  for ep: {WWorkspace.unparsed(tt) == "" : String}
  for ev: {WWorkspace.spec.of(tt) == WWorkspace.Root{spec} : WWorkspace.Read}
  for ec: {RRoot.claims(spec, rs) == True{} : Bool}
  {RRoot.root.go(RRoot.Up{ds, rs, Some{tt}} <> ups) == RRoot.Within{ds, rs} : RRoot.Found}

# LAW: and one that does not is passed by, when no entry that names no
# directory could have meant it
law root_passes_by:
  for +ds: List<&2, String>
  for +rs: List<&2, String>
  for +tt: String
  for +ups: List<&2, RRoot.Up>
  for +es: List<&2, WWorkspace.Entry>
  for +ex: List<&2, List<&2, String>>
  for +sh: List<&2, MM.Dep>
  for ep: {WWorkspace.unparsed(tt) == "" : String}
  for ev: {WWorkspace.spec.of(tt) == WWorkspace.Root{WWorkspace.Spec{es, ex, sh}} : WWorkspace.Read}
  for ec: {RRoot.claims(WWorkspace.Spec{es, ex, sh}, rs) == False{} : Bool}
  for ed: {WWorkspace.doubt(es, rs) == None{} : Maybe<&2, String>}
  {RRoot.root.go(RRoot.Up{ds, rs, Some{tt}} <> ups) == RRoot.root.go(ups) : RRoot.Found}

# LAW: a directory an entry that names no directory could have meant is
# refused, not taken for a project of its own
law root_doubt_refuses:
  for +ds: List<&2, String>
  for +rs: List<&2, String>
  for +tt: String
  for +ups: List<&2, RRoot.Up>
  for +es: List<&2, WWorkspace.Entry>
  for +ex: List<&2, List<&2, String>>
  for +sh: List<&2, MM.Dep>
  for +bad: String
  for ep: {WWorkspace.unparsed(tt) == "" : String}
  for ev: {WWorkspace.spec.of(tt) == WWorkspace.Root{WWorkspace.Spec{es, ex, sh}} : WWorkspace.Read}
  for ec: {RRoot.claims(WWorkspace.Spec{es, ex, sh}, rs) == False{} : Bool}
  for ed: {WWorkspace.doubt(es, rs) == Some{bad} : Maybe<&2, String>}
  {RRoot.root.go(RRoot.Up{ds, rs, Some{tt}} <> ups) == RRoot.Broken{WWorkspace.bad.why(bad)}
    : RRoot.Found}

# LAW: an entry with a segment no member's path has could have meant any
# directory under the segments before it
law meant_under_named:
  for +ee: WWorkspace.Entry
  for +named: List<&2, String>
  for +bad: String
  for +more: List<&2, String>
  for +below: List<&2, String>
  for ed: {WWorkspace.entry.dir(ee) == List.append(&2, String, named, bad <> more) : List<&2, String>}
  for +en: {WWorkspace.segs.ok(named) == True{} : Bool}
  for +eb: {WWorkspace.seg.ok(bad) == False{} : Bool}
  {WWorkspace.meant(ee, List.append(&2, String, named, below)) == True{} : Bool}

# LAW: an entry that names no directory, and under whose named part a
# directory lies, is found wherever it stands after entries that leave no doubt
law doubt_found:
  for +before: List<&2, WWorkspace.Entry>
  for +ee: WWorkspace.Entry
  for +after: List<&2, WWorkspace.Entry>
  for +rs: List<&2, String>
  for eb: {WWorkspace.doubt(before, rs) == None{} : Maybe<&2, String>}
  for em: {WWorkspace.meant(ee, rs) == True{} : Bool}
  {WWorkspace.doubt(List.append(&2, WWorkspace.Entry, before, ee <> after), rs) == Some{WWorkspace.entry.text(ee)}
    : Maybe<&2, String>}

# LAW: and entries that each name a directory leave no doubt
law doubt_none:
  for +es: List<&2, WWorkspace.Entry>
  for +rs: List<&2, String>
  for +ev: {WWorkspace.entries.ok(es) == True{} : Bool}
  {WWorkspace.doubt(es, rs) == None{} : Maybe<&2, String>}

# LAW: with no workspace above it, a directory is a project of its own
law root_none:
  for ups: List<&2, RRoot.Up>
  for +ev: {D2.quiet(ups) == True{} : Bool}
  {RRoot.root.go(ups) == RRoot.Alone{} : RRoot.Found}

# LAW: a workspace root claims itself, whatever its members are
law claims_self:
  for +spec: WWorkspace.Spec
  {RRoot.claims(spec, []) == True{} : Bool}

# LAW: and claims a directory below it exactly when that directory is a
# member (laws/WorkspaceMembersChosen.bend)
law claims_member:
  for +spec: WWorkspace.Spec
  for +hd: String
  for +tl: List<&2, String>
  {RRoot.claims(spec, hd <> tl) == WWorkspace.chosen(spec, hd <> tl) : Bool}

# LAW: a command run in a project of its own runs where it is
law hop_alone:
  for top: String
  {HHop.hop(top, RRoot.Alone{}) == HHop.Here{} : HHop.Hop}

# LAW: and so does one run at its workspace's root
law hop_at_root:
  for top: String
  for root: List<&2, String>
  {HHop.hop(top, RRoot.Within{root, []}) == HHop.Here{} : HHop.Hop}

# LAW: one run in a member runs again at the root's directory
law hop_member:
  for +top: String
  for +root: List<&2, String>
  for hd: String
  for tl: List<&2, String>
  {HHop.hop(top, RRoot.Within{root, hd <> tl}) == HHop.Hop{Path.join(top, WWorkspace.segs.text(root))} : HHop.Hop}

# LAW: and one whose search was refused runs nowhere, saying why
law hop_broken:
  for top: String
  for +why: String
  {HHop.hop(top, RRoot.Broken{why}) == HHop.Stop{why} : HHop.Hop}

# LAW: the run at the root is handed every word the command was run with,
# unchanged and in order
law hop_keeps_words:
  for +dir: String
  for +pwd: String
  for +prog: String
  for +words: List<&2, String>
  {D3.past(6n, HHop.line(dir, pwd, prog, words)) == words : List<&2, String>}

# ---------------------------------------------------------------------------
# a member's own commands use the root's library (laws/WorkspaceRootFound.bend)

# LAW: a library the environment sets is kept, in a workspace
law lib_keeps_env:
  for top: String
  for root: List<&2, String>
  for rel: List<&2, String>
  for +ch: Char
  for +tt: String
  {HHop.lib(top, RRoot.Within{root, rel}, SCon{ch, tt}) == HHop.Keep{} : HHop.Lib}

# LAW: and in a project of its own
law lib_keeps_env_alone:
  for top: String
  for env: String
  {HHop.lib(top, RRoot.Alone{}, env) == HHop.Keep{} : HHop.Lib}

# LAW: a member's own command whose search was refused runs nowhere, whatever
# the environment sets, saying why
law lib_broken:
  for top: String
  for why: String
  for env: String
  {HHop.lib(top, RRoot.Broken{why}, env) == HHop.Refuse{why} : HHop.Lib}

# LAW: with none set, a command run in a member uses the root's `.ez/lib`
law lib_member:
  for +top: String
  for +root: List<&2, String>
  for hd: String
  for tl: List<&2, String>
  {HHop.lib(top, RRoot.Within{root, hd <> tl}, "")
    == HHop.Set{Path.join(Path.join(top, WWorkspace.segs.text(root)), ".ez/lib")} : HHop.Lib}

# LAW: and one run at the root, or in a project of its own, uses its own, as
# it always did
law lib_own:
  for top: String
  for root: List<&2, String>
  {HHop.lib(top, RRoot.Within{root, []}, "") == HHop.Keep{} : HHop.Lib}

# LAW: in a project of its own too
law lib_alone:
  for top: String
  {HHop.lib(top, RRoot.Alone{}, "") == HHop.Keep{} : HHop.Lib}

# LAW: the run with the root's library is handed every word, unchanged and in
# order
law lib_keeps_words:
  for +lib: String
  for +pwd: String
  for +prog: String
  for +words: List<&2, String>
  {D3.past(6n, HHop.lib.line(lib, pwd, prog, words)) == words : List<&2, String>}

# LAW: a command run in a member reads the root's lock, the workspace's only
# one
law lock_member:
  for +top: String
  for +root: List<&2, String>
  for hd: String
  for tl: List<&2, String>
  {HHop.lock(top, RRoot.Within{root, hd <> tl}) == Path.join(Path.join(top, WWorkspace.segs.text(root)),
      "ez.lock.toml") : String}

# LAW: and one run at the root reads the lock beside it
law lock_own:
  for top: String
  for root: List<&2, String>
  {HHop.lock(top, RRoot.Within{root, []}) == "ez.lock.toml" : String}
