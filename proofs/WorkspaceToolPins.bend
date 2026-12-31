# proofs of laws/WorkspaceToolPins.bend
import Base
import ../src/ledger/manifest.bend as M
import ../src/ledger/render.bend as Rend
import ../src/lock/book.bend as Book
import ../src/ws/workspace.bend as WWorkspace
import ../src/ws/joint.bend as J
import ../src/ws/tools.bend as Tools
import ../laws/WorkspaceToolPins.bend as Laws
import ./WorkspaceLocksOnce.bend as POnce
import ../laws/WorkspaceLocksOnce.bend as Once

def Laws.tools_mine(_top):
  {==}

def Laws.tools_under_root(_top, _root, _rel):
  {==}

def Laws.tools_nowhere(_top, _why):
  {==}

def Laws.tools_own_files(_want, _toml, _lock):
  {==}

def Laws.tools_unreadable(_want, _why):
  {==}

# the search's steps, one answer put in at a time
def Laws.tools_reads_members(want, toml, lock, fs, spec, own, dirs, root, ms, table, members, parsed, read):
  Equal.trans(Tools.Read,
    Tools.read.spec(WWorkspace.spec.of(toml), want, toml, fs, lock),
    Tools.read.set(WWorkspace.members(spec, WWorkspace.root.of(toml), J.ledgers(fs)), want,
      Book.Book{toml, "", Tools.pins(lock)}, fs, lock),
    Tools.join(want, root, ms, lock),
    Equal.cong(WWorkspace.Read, Tools.Read, rd => Tools.read.spec(rd, want, toml, fs, lock),
      WWorkspace.spec.of(toml), WWorkspace.Root{spec}, table),
    Equal.trans(Tools.Read,
      Tools.read.set(WWorkspace.members(spec, WWorkspace.root.of(toml), J.ledgers(fs)), want,
        Book.Book{toml, "", Tools.pins(lock)}, fs, lock),
      Tools.read.root(Book.asked(Book.Book{toml, "", Tools.pins(lock)}), want, fs, dirs, lock),
      Tools.join(want, root, ms, lock),
      Equal.cong(WWorkspace.Members, Tools.Read,
        mm => Tools.read.set(mm, want, Book.Book{toml, "", Tools.pins(lock)}, fs, lock),
        WWorkspace.members(spec, WWorkspace.root.of(toml), J.ledgers(fs)), WWorkspace.Members{own, dirs}, members),
      Equal.trans(Tools.Read,
        Tools.read.root(Book.asked(Book.Book{toml, "", Tools.pins(lock)}), want, fs, dirs, lock),
        Tools.read.members(J.read.all(fs, dirs), want, root, lock),
        Tools.join(want, root, ms, lock),
        Equal.cong(M.Read, Tools.Read, rd => Tools.read.root(rd, want, fs, dirs, lock),
          Book.asked(Book.Book{toml, "", Tools.pins(lock)}), M.Good{root}, parsed),
        Equal.cong(J.Read, Tools.Read, rd => Tools.read.members(rd, want, root, lock),
          J.read.all(fs, dirs), J.Read{ms}, read))))

def Laws.tools_joined(want, root, ms, lock, agree, kept):
  +mine = Tools.asked(want, J.all.tools(root, ms))
  Equal.trans(Tools.Read,
    Tools.joined(J.tools.agree(mine), mine, root, ms, lock),
    Tools.locked(Tools.edited(mine, Tools.recorded(lock)), root, ms, lock),
    Tools.Read{Some{Rend.show(Tools.model(root, ms))}, lock},
    Equal.cong(Bool, Tools.Read, bb => Tools.joined(bb, mine, root, ms, lock), J.tools.agree(mine), True{}, agree),
    Equal.cong(Maybe<&2, M.Cli>, Tools.Read, got => Tools.locked(got, root, ms, lock),
      Tools.edited(mine, Tools.recorded(lock)), None{}, kept))

# the model's tools are each name's first declaration, which the joint
# ledger's law finds as the whole list does
def Laws.tools_every_ledger(root, ms, name):
  match root:
    case M.Manifest{_n, _e, _b, _h, _pa, _pv, _ds, +ts}:
      Once.tools_firsts_find(List.append(&2, M.Cli, ts, J.members.tools(ms)), name)

def Laws.tools_root_hub(root, _ms):
  match root:
    case M.Manifest{_n, _e, _b, _h, _pa, _pv, _ds, _ts}:
      {==}

def Laws.tools_differ_refused(want, root, ms, lock, differ):
  +mine = Tools.asked(want, J.all.tools(root, ms))
  Equal.cong(Bool, Tools.Read, bb => Tools.joined(bb, mine, root, ms, lock), J.tools.agree(mine), False{}, differ)

def Laws.tools_sync_asks_all(_ts):
  {==}

def Laws.tools_asks_none(_name):
  {==}

def Laws.tools_asks_named(name, hd, tl, same):
  Equal.cong(Bool, List<&2, M.Cli>, bb => Tools.asked.put(bb, hd, Tools.asked.named(tl, name)),
    String.eq(M.tool.name(hd), name), True{}, same)

def Laws.tools_asks_other(name, hd, tl, other):
  Equal.cong(Bool, List<&2, M.Cli>, bb => Tools.asked.put(bb, hd, Tools.asked.named(tl, name)),
    String.eq(M.tool.name(hd), name), False{}, other)

# no declaration asked about, so nothing differs and nothing was edited
def Laws.tools_free_target(name, root, ms, lock, free):
  Equal.cong(List<&2, M.Cli>, Tools.Read,
    mine => Tools.joined(J.tools.agree(mine), mine, root, ms, lock),
    Tools.asked(Some{name}, J.all.tools(root, ms)), [], free)

def Laws.tools_stale(pin, recs, has):
  Equal.cong(Bool, Bool,
    bb => Bool.and(Bool.not(bb), Bool.not(Book.tool.held("", pin, M.tool.find(recs, M.tool.name(pin))))),
    String.is_empty(M.tool.name(M.tool.find(recs, M.tool.name(pin)))), False{}, has)

def Laws.tools_edited_first(hd, tl, recs, stale):
  Equal.cong(Bool, Maybe<&2, M.Cli>, bb => Tools.edited.put(bb, hd, Tools.edited(tl, recs)),
    Tools.stale(hd, recs), True{}, stale)

def Laws.tools_edited_passes(hd, tl, recs, kept):
  Equal.cong(Bool, Maybe<&2, M.Cli>, bb => Tools.edited.put(bb, hd, Tools.edited(tl, recs)),
    Tools.stale(hd, recs), False{}, kept)

def Laws.tools_edited_named(want, root, ms, lock, pin, agree, edited):
  +mine = Tools.asked(want, J.all.tools(root, ms))
  Equal.trans(Tools.Read,
    Tools.joined(J.tools.agree(mine), mine, root, ms, lock),
    Tools.locked(Tools.edited(mine, Tools.recorded(lock)), root, ms, lock),
    Tools.Stop{"ez: tools." ++ M.tool.name(pin) ++ " in " ++ Tools.holder(root, ms, pin)
      ++ " is not what ez.lock.toml pins; run ez lock"},
    Equal.cong(Bool, Tools.Read, bb => Tools.joined(bb, mine, root, ms, lock), J.tools.agree(mine), True{}, agree),
    Equal.cong(Maybe<&2, M.Cli>, Tools.Read, got => Tools.locked(got, root, ms, lock),
      Tools.edited(mine, Tools.recorded(lock)), Some{pin}, edited))

def Laws.tools_holder_root(root, ms, pin, has):
  Equal.cong(Bool, String, bb => Tools.holder.at(bb, ms, pin),
    Tools.declares(Tools.root.tools(root), pin), True{}, has)

def Laws.tools_holder_member(root, dir, mm, ms, pin, not, has):
  Equal.trans(String,
    Tools.holder(root, J.Member{dir, mm} <> ms, pin),
    Tools.first(Tools.holders(J.Member{dir, mm} <> ms, pin)),
    Tools.ledger.at(dir),
    Equal.cong(Bool, String, bb => Tools.holder.at(bb, J.Member{dir, mm} <> ms, pin),
      Tools.declares(Tools.root.tools(root), pin), False{}, not),
    Equal.cong(Bool, String,
      bb => Tools.first(Tools.holder.put(bb, dir, Tools.holders(ms, pin))),
      Tools.declares(J.members.tools([J.Member{dir, mm}]), pin), True{}, has))

# whether the root declares it is put in first; a member that does not adds
# nothing to the paths
def holder_passes_arm(
  rooted: Bool,
  +dir: List<&2, String>,
  +mm: M.Manifest,
  +ms: List<&2, J.Member>,
  +pin: M.Cli,
  not: {Tools.declares(J.members.tools([J.Member{dir, mm}]), pin) == False{} : Bool}
) -> {Tools.holder.at(rooted, J.Member{dir, mm} <> ms, pin) == Tools.holder.at(rooted, ms, pin) : String}:
  match rooted:
    case True{}:
      {==}
    case False{}:
      Equal.cong(Bool, String, bb => Tools.first(Tools.holder.put(bb, dir, Tools.holders(ms, pin))),
        Tools.declares(J.members.tools([J.Member{dir, mm}]), pin), False{}, not)

def Laws.tools_holder_passes(root, dir, mm, ms, pin, not):
  holder_passes_arm(Tools.declares(Tools.root.tools(root), pin), dir, mm, ms, pin, not)
