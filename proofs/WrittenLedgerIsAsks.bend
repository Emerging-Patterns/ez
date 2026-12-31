# proofs of laws/WrittenLedgerIsAsks.bend
import Base
import ../src/check/eq.bend as Eq
import ../src/ledger/manifest.bend as M
import ../src/ledger/render.bend as Rend
import ../src/lock/plan.bend as P
import ../src/lock/world.bend as W
import ../src/lock/up.bend as Up
import ../src/lock/book.bend as Book
import ../src/lock/asks.bend as Asks
import ../src/add/world.bend as A
import ../src/add/plan.bend as AP
import ../src/ws/workspace.bend as WWorkspace
import ../src/ws/up.bend as UUp
import ../laws/WrittenLedgerIsAsks.bend as Laws
import ./lemmas/AsksReadBack.bend as M1
import ./lemmas/UpgradeLeavesLedger.bend as M2

# ---------------------------------------------------------------------------
# a dependency

def Laws.hub_is_its_name(_was, name, hash, entry, nv, named):
  %Equal.sym(Bool, String.is_empty(nv), False{}, named)
    : {Asks.hub.ask(_, nv, name, hash, entry) == M.Dep{name, "", "", M.Hub{nv}} : M.Dep}
  {==}

def Laws.hub_is_its_hash(_was, _name, _hash, _entry):
  {==}

def Laws.git_is_its_tag(was, name, _hash, entry, url, rev, tag, _root, _nar, vend, tagged):
  %Equal.sym(Bool, String.is_empty(tag), False{}, tagged)
    : {M.Dep{name, "", Asks.entry.ask(Asks.gave(was, name), entry),
        M.Git{url, Asks.rev.ask(_, rev), tag, ".", "", vend}}
      == M.Dep{name, "", Asks.entry.ask(Asks.gave(was, name), entry), M.Git{url, "", tag, ".", "", vend}} : M.Dep}
  {==}

def Laws.git_is_its_commit(_was, _name, _hash, _entry, _url, _rev, _root, _nar, _vend):
  {==}

def Laws.member_as_it_was(_was, _name, _hash, _entry, _path, _nv):
  {==}

def Laws.entry_when_given(given, _entry):
  match given:
    case True{}:
      {==}
    case False{}:
      {==}

# The section `ez add` puts in front is the one a search for its name finds.
def Laws.add_gives_its_entry(w):
  %Equal.sym(Bool, String.eq(AP.name(w), AP.name(w)), True{}, Eq.string_eq_self(AP.name(w)))
    : {Bool.not(String.is_empty(M.dep.entry(M.find.pick(_, M.Dep{AP.name(w), "", A.entry.arg(w), M.Hub{""}},
        M.find(Asks.written(A.ledger(w)), AP.name(w))))))
      == Bool.not(String.is_empty(A.entry.arg(w))) : Bool}
  {==}

def Laws.add_keeps_given_entries(w, name, other):
  %Equal.sym(Bool, String.eq(AP.name(w), name), False{}, other)
    : {Bool.not(String.is_empty(M.dep.entry(M.find.pick(_, M.Dep{AP.name(w), "", A.entry.arg(w), M.Hub{""}},
        M.find(Asks.written(A.ledger(w)), name)))))
      == Asks.gave(Asks.written(A.ledger(w)), name) : Bool}
  {==}

# ---------------------------------------------------------------------------
# a tool

def Laws.tool_is_its_tag(name, entry, bin, url, rev, tag, root, nar, vend, erev, enar, tagged):
  %Equal.sym(Bool, String.is_empty(rev), False{}, erev)
    : {M.Cli{name, entry, bin, Asks.tool.src(Bool.and(Bool.not(_), Bool.not(String.is_empty(nar))),
        M.Git{url, rev, tag, root, nar, vend})}
      == M.Cli{name, entry, bin, M.Git{url, "", tag, ".", "", vend}} : M.Cli}
  %Equal.sym(Bool, String.is_empty(nar), False{}, enar)
    : {M.Cli{name, entry, bin, Asks.tool.src(Bool.not(_), M.Git{url, rev, tag, root, nar, vend})}
      == M.Cli{name, entry, bin, M.Git{url, "", tag, ".", "", vend}} : M.Cli}
  %Equal.sym(Bool, String.is_empty(tag), False{}, tagged)
    : {M.Cli{name, entry, bin, M.Git{url, Asks.rev.ask(_, rev), tag, ".", "", vend}}
      == M.Cli{name, entry, bin, M.Git{url, "", tag, ".", "", vend}} : M.Cli}
  {==}

def Laws.tool_is_its_commit(name, entry, bin, url, rev, root, nar, vend, erev, enar):
  %Equal.sym(Bool, String.is_empty(rev), False{}, erev)
    : {M.Cli{name, entry, bin, Asks.tool.src(Bool.and(Bool.not(_), Bool.not(String.is_empty(nar))),
        M.Git{url, rev, "", root, nar, vend})}
      == M.Cli{name, entry, bin, M.Git{url, rev, "", ".", "", vend}} : M.Cli}
  %Equal.sym(Bool, String.is_empty(nar), False{}, enar)
    : {M.Cli{name, entry, bin, Asks.tool.src(Bool.not(_), M.Git{url, rev, "", root, nar, vend})}
      == M.Cli{name, entry, bin, M.Git{url, rev, "", ".", "", vend}} : M.Cli}
  {==}

def Laws.open_tool_as_it_was(name, entry, bin, src, open):
  %Equal.sym(Bool, Book.source.whole(src), False{}, open)
    : {M.Cli{name, entry, bin, Asks.tool.src(_, src)} == M.Cli{name, entry, bin, src} : M.Cli}
  {==}

# ---------------------------------------------------------------------------
# the rest of the file

# LAW: the dependency a search picks, as an ask, is the ask it picks
law pick_ask:
  for hit: Bool
  for +was: List<&2, M.Dep>
  for +own: M.Dep
  for +rest: M.Dep
  {M.find.pick(hit, Asks.dep.ask(was, own), Asks.dep.ask(was, rest)) == Asks.dep.ask(was, M.find.pick(hit, own, rest))
    : M.Dep}

def pick_ask(hit, _was, _own, _rest):
  match hit:
    case True{}:
      {==}
    case False{}:
      {==}

# An ask keeps its name, so a search stops at the same place.
def Laws.each_dep_is_its_ask(was, ds, name):
  match ds:
    case []:
      {==}
    case +hd <> +tl:
      %Equal.sym(M.Dep, M.find(Asks.deps.ask(was, tl), name), Asks.dep.ask(was, M.find(tl, name)),
        Laws.each_dep_is_its_ask(was, tl, name))
        : {M.find.at(Asks.dep.ask(was, hd), _, name) == Asks.dep.ask(was, M.find.at(hd, M.find(tl, name), name))
          : M.Dep}
      %Equal.sym(M.Dep, M.find.at(hd, M.find(tl, name), name),
        M.find.pick(String.eq(M.dep.name(hd), name), hd, M.find(tl, name)), M1.find_at(hd, M.find(tl, name), name))
        : {M.find.at(Asks.dep.ask(was, hd), Asks.dep.ask(was, M.find(tl, name)), name) == Asks.dep.ask(was, _) : M.Dep}
      %Equal.sym(M.Dep, M.find.at(Asks.dep.ask(was, hd), Asks.dep.ask(was, M.find(tl, name)), name),
        M.find.pick(String.eq(M.dep.name(Asks.dep.ask(was, hd)), name), Asks.dep.ask(was, hd),
          Asks.dep.ask(was, M.find(tl, name))),
        M1.find_at(Asks.dep.ask(was, hd), Asks.dep.ask(was, M.find(tl, name)), name))
        : {_ == Asks.dep.ask(was, M.find.pick(String.eq(M.dep.name(hd), name), hd, M.find(tl, name))) : M.Dep}
      %Equal.sym(String, M.dep.name(Asks.dep.ask(was, hd)), M.dep.name(hd), M1.ask_name(was, hd))
        : {M.find.pick(String.eq(_, name), Asks.dep.ask(was, hd), Asks.dep.ask(was, M.find(tl, name)))
          == Asks.dep.ask(was, M.find.pick(String.eq(M.dep.name(hd), name), hd, M.find(tl, name))) : M.Dep}
      pick_ask(String.eq(M.dep.name(hd), name), was, hd, M.find(tl, name))

# LAW: and the tool a search picks
law pick_tool_ask:
  for hit: Bool
  for +own: M.Cli
  for +rest: M.Cli
  {M.tool.find.pick(hit, Asks.tool.ask(own), Asks.tool.ask(rest)) == Asks.tool.ask(M.tool.find.pick(hit, own, rest))
    : M.Cli}

def pick_tool_ask(hit, _own, _rest):
  match hit:
    case True{}:
      {==}
    case False{}:
      {==}

def Laws.each_tool_is_its_ask(ts, name):
  match ts:
    case []:
      {==}
    case +hd <> +tl:
      %Equal.sym(M.Cli, M.tool.find(Asks.tools.ask(tl), name), Asks.tool.ask(M.tool.find(tl, name)),
        Laws.each_tool_is_its_ask(tl, name))
        : {M.tool.find.pick(String.eq(M.tool.name(Asks.tool.ask(hd)), name), Asks.tool.ask(hd), _)
          == Asks.tool.ask(M.tool.find.pick(String.eq(M.tool.name(hd), name), hd, M.tool.find(tl, name))) : M.Cli}
      %Equal.sym(String, M.tool.name(Asks.tool.ask(hd)), M.tool.name(hd), M1.tool_ask_name(hd))
        : {M.tool.find.pick(String.eq(_, name), Asks.tool.ask(hd), Asks.tool.ask(M.tool.find(tl, name)))
          == Asks.tool.ask(M.tool.find.pick(String.eq(M.tool.name(hd), name), hd, M.tool.find(tl, name))) : M.Cli}
      pick_tool_ask(String.eq(M.tool.name(hd), name), hd, M.tool.find(tl, name))

def Laws.deps_keep_order(was, ds):
  match ds:
    case []:
      {==}
    case +hd <> +tl:
      %Equal.sym(String, M.dep.name(Asks.dep.ask(was, hd)), M.dep.name(hd), M1.ask_name(was, hd))
        : {_ <> Laws.dep.names(Asks.deps.ask(was, tl)) == M.dep.name(hd) <> Laws.dep.names(tl) : List<&2, String>}
      Equal.cong(List<&2, String>, List<&2, String>, ns => M.dep.name(hd) <> ns,
        Laws.dep.names(Asks.deps.ask(was, tl)), Laws.dep.names(tl), Laws.deps_keep_order(was, tl))

def Laws.tools_keep_order(ts):
  match ts:
    case []:
      {==}
    case +hd <> +tl:
      %Equal.sym(String, M.tool.name(Asks.tool.ask(hd)), M.tool.name(hd), M1.tool_ask_name(hd))
        : {_ <> Laws.tool.names(Asks.tools.ask(tl)) == M.tool.name(hd) <> Laws.tool.names(tl) : List<&2, String>}
      Equal.cong(List<&2, String>, List<&2, String>, ns => M.tool.name(hd) <> ns,
        Laws.tool.names(Asks.tools.ask(tl)), Laws.tool.names(tl), Laws.tools_keep_order(tl))

def Laws.package_as_it_was(_was, _name, _entry, _bin, _hub, _pubas, _pubver, _ds, _ts):
  {==}

# ---------------------------------------------------------------------------
# an upgrade

# LAW: what an upgrade wrote, once the ledger it moved to is known
law text_shown:
  for +text: String
  for +was: List<&2, M.Dep>
  for +model: M.Read
  for +mm: M.Manifest
  for moved: Bool
  for hw: {moved == True{} : Bool} & {text == Asks.text.read(was, model) : String}
  for made: {model == M.Good{mm} : M.Read}
  {text == Asks.show(was, mm) : String}

def text_shown(text, was, model, mm, _moved, hw, made):
  (_yes, shown) = hw
  Equal.trans(String, text, Asks.text.read(was, model), Asks.show(was, mm), shown,
    Equal.cong(M.Read, String, r => Asks.text.read(was, r), model, M.Good{mm}, made))

def Laws.upgrade_writes_asks(w, mm, text, made, put, miss):
  match w:
    case W.World{args, +ledger, +listing, +replies, +ups}:
      match args:
        case W.Args{up, +only, +here}:
          match up:
            case False{}:
              Eq.bit.absurd(&2, {text == Asks.show(Asks.written(ledger), mm) : String},
                M2.plain_wrote(only, here, ledger, listing, replies, ups, text, put))
            case True{}:
              +nx = Up.next(only, W.parsed(ledger), ups)
              +out = Asks.next(ledger, nx)
              text_shown(text, Asks.written(ledger), Up.next.model(nx), mm, Up.next.moved(nx),
                M2.leaves_wrote(P.decide(W.inputs.of(out, listing, replies)), nx, ledger,
                  P.fetched(W.replies.of(out, replies)), W.judged.of(out, replies), text,
                  M2.next_leaves(only, W.parsed(ledger), ups), put, miss),
                made)

def Laws.member_upgrade_writes_asks(own, book, dirs, joint, mm, good, member, moved):
  +dir = WWorkspace.ledger.dir(own)
  +back = UUp.ledger.back(mm, joint)
  +was = Asks.written(Some{book})
  +write : List<&2, P.Effect> = [P.Write{WWorkspace.segs.text(dir) ++ "/ez.toml", Asks.show(was, back)}]
  %Equal.sym(Bool, WWorkspace.has(dirs, dir), True{}, member)
    : {UUp.found.pick(_, book, dir, joint) == write : List<&2, P.Effect>}
  %Equal.sym(M.Read, Book.read(book), M.Good{mm}, good)
    : {UUp.member.write(_, was, dir, joint) == write : List<&2, P.Effect>}
  %Equal.sym(Bool, String.eq(Rend.show(mm), Rend.show(back)), False{}, moved)
    : {Bool.pick(List<&2, P.Effect>, _, [], write) == write : List<&2, P.Effect>}
  {==}

def Laws.root_upgrade_writes_asks(_own, dirs, book, spec, fs, joint, mm, good, moved):
  +back = UUp.ledger.back(mm, joint)
  +was = Asks.written(Some{book})
  +root = WWorkspace.root.of(Book.text(book))
  +next = UUp.spec.moved(spec, Book.held(book), joint)
  +text = UUp.root.text(Asks.ledger(was, back), next, root)
  +write : List<&2, P.Effect> = [P.Write{"ez.toml", text}]
  +rest = UUp.members.write(fs, dirs, joint)
  %Equal.sym(M.Read, Book.read(book), M.Good{mm}, good)
    : {List.append(&2, P.Effect, UUp.root.write(_, was, spec, root, joint, Book.held(book)), rest)
      == List.append(&2, P.Effect, write, rest) : List<&2, P.Effect>}
  %Equal.sym(Bool, String.eq(Rend.show(mm), Rend.show(back)), False{}, moved)
    : {List.append(&2, P.Effect, UUp.root.put(Bool.not(Bool.and(_, String.eq(UUp.spec.text(spec),
        UUp.spec.text(next)))), text), rest)
      == List.append(&2, P.Effect, write, rest) : List<&2, P.Effect>}
  {==}
