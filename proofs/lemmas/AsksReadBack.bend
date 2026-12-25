# that a ledger written as its asks, read beside its own pins, is that ledger
import Base
import ../../src/check/eq.bend as Eq
import ../../src/check/str.bend as Str
import ../../src/pkg/path.bend as Path
import ../../src/ledger/manifest.bend as M
import ../../src/ledger/render.bend as Rend
import ../../src/lock/lock.bend as L
import ../../src/lock/book.bend as Book
import ../../src/lock/asks.bend as Asks
import ../../laws/OldLedgerReadsAlone.bend as L1
import ../../laws/LockPinsReadBack.bend as L2
import ../../laws/defs/SectionsGivenOnce.bend as D1
import ../../laws/defs/LedgerReadsBackPremise.bend as D2
import ../../laws/defs/WorldAfterLock.bend as D3
import ../OldLedgerReadsAlone.bend as POldLedgerReadsAlone
import ../LockPinsReadBack.bend as PLockPinsReadBack

# ---------------------------------------------------------------------------
# one ask, answered by what it was made from

# LAW: a disjunction with a truth on its right is one
law or_true:
  for left: Bool
  {Bool.or(left, True{}) == True{} : Bool}

def or_true(left):
  match left:
    case True{}:
      {==}
    case False{}:
      {==}

# LAW: an entry, written or not, is one the record has
law entry_same:
  for given: Bool
  for +entry: String
  {Book.same.if(Asks.entry.ask(given, entry), entry) == True{} : Bool}

def entry_same(given, entry):
  match given:
    case True{}:
      %Equal.sym(Bool, String.eq(entry, entry), True{}, Eq.string_eq_self(entry))
        : {Bool.or(String.is_empty(entry), _) == True{} : Bool}
      or_true(String.is_empty(entry))
    case False{}:
      {==}

# LAW: and so is a commit
law rev_same:
  for untagged: Bool
  for +rev: String
  {Book.same.if(Asks.rev.ask(untagged, rev), rev) == True{} : Bool}

def rev_same(untagged, rev):
  match untagged:
    case True{}:
      %Equal.sym(Bool, String.eq(rev, rev), True{}, Eq.string_eq_self(rev))
        : {Bool.or(String.is_empty(rev), _) == True{} : Bool}
      or_true(String.is_empty(rev))
    case False{}:
      {==}

# LAW: a git source that names its repo answers its own ask
law git_answers:
  for +url: String
  for +rev: String
  for +tag: String
  for +root: String
  for +nar: String
  for +vend: Bool
  for +eu: {Bool.not(String.is_empty(url)) == True{} : Bool}
  {Book.source.answers("", M.Git{url, Asks.rev.ask(String.is_empty(tag), rev), tag, ".", "", vend},
      M.Git{url, rev, tag, root, nar, vend})
    == True{} : Bool}

def git_answers(url, rev, tag, _root, _nar, _vend, eu):
  +same = Book.same.if(Asks.rev.ask(String.is_empty(tag), rev), rev)
  Str.and_true(Bool.not(String.is_empty(url)),
    Bool.and(Book.same.url("", url, url), Bool.and(String.eq(tag, tag), Bool.and(same, True{}))), eu,
    Str.and_true(Book.same.url("", url, url), Bool.and(String.eq(tag, tag), Bool.and(same, True{})),
      Eq.string_eq_self(Path.anchor("", url)),
      Str.and_true(String.eq(tag, tag), Bool.and(same, True{}), Eq.string_eq_self(tag),
        Str.and_true(same, True{}, rev_same(String.is_empty(tag), rev), {==}))))

# LAW: a root that is there is read as it is
law root_there:
  for +root: String
  for er: {Bool.not(String.is_empty(root)) == True{} : Bool}
  {M.root.or(root) == root : String}

def root_there(root, er):
  match root:
    case SNil{}:
      Eq.bit.absurd(&2, {M.root.or("") == "" : String}, er)
    case SCon{_c, _cs}:
      {==}

# LAW: an ask with no pin that a record answers is joined with it
law fill_joined:
  for +asked: M.Dep
  for +rec: M.Dep
  for ew: {Book.dep.whole(asked) == False{} : Bool}
  for ea: {Book.dep.answers("", asked, rec) == True{} : Bool}
  {Book.dep.fill("", asked, rec) == Book.dep.join(asked, rec) : M.Dep}

def fill_joined(asked, rec, ew, ea):
  PLockPinsReadBack.fill_joins("", asked, rec, ew, ea)

# LAW: a dependency that can be written, read from its ask and itself, is
# itself: a hub package by its name
law hub_back:
  for +was: List<&2, M.Dep>
  for +name: String
  for +hash: String
  for +entry: String
  for nv: String
  for +eh: {Bool.not(String.is_empty(hash)) == True{} : Bool}
  {Book.dep.fill("", Asks.dep.ask(was, M.Dep{name, hash, entry, M.Hub{nv}}), M.Dep{name, hash, entry, M.Hub{nv}})
    == M.Dep{name, hash, entry, M.Hub{nv}} : M.Dep}

def hub_back(_was, name, hash, entry, nv, eh):
  match nv:
    case SNil{}:
      +dep : M.Dep = M.Dep{name, hash, entry, M.Hub{""}}
      L1.whole_dep_alone("", dep, dep, eh)
    case SCon{+c, +cs}:
      +nn : String = SCon{c, cs}
      fill_joined(M.Dep{name, "", "", M.Hub{nn}}, M.Dep{name, hash, entry, M.Hub{nn}}, {==},
        Str.and_true(Bool.not(String.is_empty(hash)), String.eq(nn, nn), eh, Eq.string_eq_self(nn)))

# LAW: and a git source by its repo and its tag or its commit
law git_back:
  for +was: List<&2, M.Dep>
  for +name: String
  for +hash: String
  for +entry: String
  for +url: String
  for +rev: String
  for +tag: String
  for +root: String
  for +nar: String
  for +vend: Bool
  for +eh: {Bool.not(String.is_empty(hash)) == True{} : Bool}
  for +eu: {Bool.not(String.is_empty(url)) == True{} : Bool}
  for +er: {Bool.not(String.is_empty(root)) == True{} : Bool}
  {Book.dep.fill("", Asks.dep.ask(was, M.Dep{name, hash, entry, M.Git{url, rev, tag, root, nar, vend}}),
      M.Dep{name, hash, entry, M.Git{url, rev, tag, root, nar, vend}})
    == M.Dep{name, hash, entry, M.Git{url, rev, tag, root, nar, vend}} : M.Dep}

def git_back(was, name, hash, entry, url, rev, tag, root, nar, vend, eh, eu, er):
  +ae = Asks.entry.ask(Asks.gave(was, name), entry)
  +asrc : M.Source = M.Git{url, Asks.rev.ask(String.is_empty(tag), rev), tag, ".", "", vend}
  +src : M.Source = M.Git{url, rev, tag, root, nar, vend}
  %root_there(root, er)
    : {Book.dep.fill("", M.Dep{name, "", ae, asrc}, M.Dep{name, hash, entry, src})
      == M.Dep{name, hash, entry, M.Git{url, rev, tag, _, nar, vend}} : M.Dep}
  fill_joined(M.Dep{name, "", ae, asrc}, M.Dep{name, hash, entry, src}, {==},
    Str.and_true(Bool.not(String.is_empty(hash)),
      Bool.and(Book.same.if(ae, entry), Book.source.answers("", asrc, src)), eh,
      Str.and_true(Book.same.if(ae, entry), Book.source.answers("", asrc, src),
        entry_same(Asks.gave(was, name), entry), git_answers(url, rev, tag, root, nar, vend, eu))))

# LAW: so any source is
law dep_back.src:
  for src: M.Source
  for +was: List<&2, M.Dep>
  for +name: String
  for +hash: String
  for +entry: String
  for +eh: {Rend.hash.ok(src, hash) == True{} : Bool}
  for +es: {Rend.source.ok(src) == True{} : Bool}
  {Book.dep.fill("", Asks.dep.ask(was, M.Dep{name, hash, entry, src}), M.Dep{name, hash, entry, src})
    == M.Dep{name, hash, entry, src} : M.Dep}

def dep_back.src(src, was, name, hash, entry, eh, es):
  match src:
    case M.Hub{+nv}:
      hub_back(was, name, hash, entry, nv, Eq.and.left(Bool.not(String.is_empty(hash)), Rend.clean(hash), eh))
    case M.Git{+url, +rev, +tag, +root, +nar, +vend}:
      +named = Bool.and(Bool.not(String.is_empty(url)), Bool.not(String.is_empty(root)))
      +rest = Bool.and(Bool.and(Rend.clean(url), Rend.clean(rev)),
        Bool.and(Rend.clean(tag), Bool.and(Rend.clean(root), Rend.clean(nar))))
      +both = Eq.and.left(named, rest, es)
      git_back(was, name, hash, entry, url, rev, tag, root, nar, vend,
        Eq.and.left(Bool.not(String.is_empty(hash)), Rend.clean(hash), eh),
        Eq.and.left(Bool.not(String.is_empty(url)), Bool.not(String.is_empty(root)), both),
        Eq.and.right(Bool.not(String.is_empty(url)), Bool.not(String.is_empty(root)), both))
    case M.Member{_path, _nv}:
      {==}

# LAW: so every dependency is
law dep_back:
  for +was: List<&2, M.Dep>
  for dep: M.Dep
  for +ok: {Rend.dep.ok(dep) == True{} : Bool}
  {Book.dep.fill("", Asks.dep.ask(was, dep), dep) == dep : M.Dep}

def dep_back(was, dep, ok):
  match dep:
    case M.Dep{+name, +hash, +entry, +src}:
      +eh = Eq.and.right(Rend.clean(name), Rend.hash.ok(src, hash),
        Eq.and.left(Bool.and(Rend.clean(name), Rend.hash.ok(src, hash)),
          Bool.and(Rend.clean(entry), Rend.source.ok(src)), ok))
      +es = Eq.and.right(Rend.clean(entry), Rend.source.ok(src),
        Eq.and.right(Bool.and(Rend.clean(name), Rend.hash.ok(src, hash)),
          Bool.and(Rend.clean(entry), Rend.source.ok(src)), ok))
      dep_back.src(src, was, name, hash, entry, eh, es)

# ---------------------------------------------------------------------------
# a tool's ask

# LAW: nothing and a falsehood is one
law and_false:
  for left: Bool
  {Bool.and(left, False{}) == False{} : Bool}

def and_false(left):
  match left:
    case True{}:
      {==}
    case False{}:
      {==}

# LAW: a tool's source, read from its ask and itself, is itself, by whether it
# holds its pin
law tool_src_back:
  for own: Bool
  for +url: String
  for +rev: String
  for +tag: String
  for +root: String
  for +nar: String
  for +vend: Bool
  for +eo: {Book.source.whole(M.Git{url, rev, tag, root, nar, vend}) == own : Bool}
  for +eu: {Bool.not(String.is_empty(url)) == True{} : Bool}
  for +er: {Bool.not(String.is_empty(root)) == True{} : Bool}
  {Book.tool.pick(Book.tool.reads("", Asks.tool.src(own, M.Git{url, rev, tag, root, nar, vend}),
      M.Git{url, rev, tag, root, nar, vend}),
      Asks.tool.src(own, M.Git{url, rev, tag, root, nar, vend}), M.Git{url, rev, tag, root, nar, vend})
    == M.Git{url, rev, tag, root, nar, vend} : M.Source}

def tool_src_back(own, url, rev, tag, root, nar, vend, eo, eu, er):
  match own:
    case True{}:
      +src : M.Source = M.Git{url, rev, tag, root, nar, vend}
      +arev = Asks.rev.ask(String.is_empty(tag), rev)
      +asrc : M.Source = M.Git{url, arev, tag, ".", "", vend}
      %Equal.sym(Bool, Bool.and(Bool.not(String.is_empty(arev)), False{}), False{},
        and_false(Bool.not(String.is_empty(arev))))
        : {Book.tool.pick(Bool.and(Bool.not(_), Bool.and(Book.source.whole(src), Book.source.answers("", asrc, src))),
            asrc, src) == src : M.Source}
      %Equal.sym(Bool, Bool.and(Book.source.whole(src), Book.source.answers("", asrc, src)), True{},
        Str.and_true(Book.source.whole(src), Book.source.answers("", asrc, src), eo,
          git_answers(url, rev, tag, root, nar, vend, eu)))
        : {Book.tool.pick(_, asrc, src) == src : M.Source}
      %root_there(root, er)
        : {Book.source.join(asrc, src) == M.Git{url, rev, tag, _, nar, vend} : M.Source}
      {==}
    case False{}:
      +src : M.Source = M.Git{url, rev, tag, root, nar, vend}
      %Equal.sym(Bool, Book.source.whole(src), False{}, eo)
        : {Book.tool.pick(Bool.and(Bool.not(_), Bool.and(_, Book.source.answers("", src, src))), src, src) == src
          : M.Source}
      {==}

# LAW: so a tool that can be written is
law tool_back:
  for tool: M.Cli
  for +ok: {Rend.tool.ok(tool) == True{} : Bool}
  {Book.tool.fill("", Asks.tool.ask(tool), tool) == tool : M.Cli}

def tool_back(tool, ok):
  match tool:
    case M.Cli{+name, +entry, +bin, src}:
      match src:
        case M.Hub{_nv}:
          {==}
        case M.Member{_path, _nv}:
          {==}
        case M.Git{+url, +rev, +tag, +root, +nar, +vend}:
          +git : M.Source = M.Git{url, rev, tag, root, nar, vend}
          +es = Eq.and.right(Bool.and(Rend.clean(entry), Rend.clean(bin)), Rend.source.ok(git),
            Eq.and.right(Rend.clean(name),
              Bool.and(Bool.and(Rend.clean(entry), Rend.clean(bin)), Rend.source.ok(git)), ok))
          +named = Bool.and(Bool.not(String.is_empty(url)), Bool.not(String.is_empty(root)))
          +rest = Bool.and(Bool.and(Rend.clean(url), Rend.clean(rev)),
            Bool.and(Rend.clean(tag), Bool.and(Rend.clean(root), Rend.clean(nar))))
          +both = Eq.and.left(named, rest, es)
          Equal.cong(M.Source, M.Cli, x => M.Cli{name, entry, bin, x},
            Book.tool.pick(Book.tool.reads("", Asks.tool.src(Book.source.whole(git), git), git),
              Asks.tool.src(Book.source.whole(git), git), git), git,
            tool_src_back(Book.source.whole(git), url, rev, tag, root, nar, vend, {==},
              Eq.and.left(Bool.not(String.is_empty(url)), Bool.not(String.is_empty(root)), both),
              Eq.and.right(Bool.not(String.is_empty(url)), Bool.not(String.is_empty(root)), both)))

# ---------------------------------------------------------------------------
# every section

# LAW: a dependency's ask keeps its name
law ask_name:
  for +was: List<&2, M.Dep>
  for dep: M.Dep
  {M.dep.name(Asks.dep.ask(was, dep)) == M.dep.name(dep) : String}

def ask_name(_was, dep):
  match dep:
    case M.Dep{+name, +hash, +entry, src}:
      match src:
        case M.Hub{nv}:
          match nv:
            case SNil{}:
              {==}
            case SCon{_c, _cs}:
              {==}
        case M.Git{_url, _rev, _tag, _root, _nar, _vend}:
          {==}
        case M.Member{_path, _nv}:
          {==}

# LAW: so the asks miss a name exactly when the dependencies do
law asks_miss:
  for +was: List<&2, M.Dep>
  for ds: List<&2, M.Dep>
  for +name: String
  {D1.deps.miss(Asks.deps.ask(was, ds), name) == D1.deps.miss(ds, name) : Bool}

def asks_miss(was, ds, name):
  match ds:
    case []:
      {==}
    case +hd <> +tl:
      %Equal.sym(String, M.dep.name(Asks.dep.ask(was, hd)), M.dep.name(hd), ask_name(was, hd))
        : {Bool.and(Bool.not(String.eq(name, _)), D1.deps.miss(Asks.deps.ask(was, tl), name))
          == Bool.and(Bool.not(String.eq(name, M.dep.name(hd))), D1.deps.miss(tl, name)) : Bool}
      Equal.cong(Bool, Bool, b => Bool.and(Bool.not(String.eq(name, M.dep.name(hd))), b),
        D1.deps.miss(Asks.deps.ask(was, tl), name), D1.deps.miss(tl, name), asks_miss(was, tl, name))

# LAW: and give each name once exactly when they do
law asks_once:
  for +was: List<&2, M.Dep>
  for ds: List<&2, M.Dep>
  {D1.deps.once(Asks.deps.ask(was, ds)) == D1.deps.once(ds) : Bool}

def asks_once(was, ds):
  match ds:
    case []:
      {==}
    case +hd <> +tl:
      %Equal.sym(String, M.dep.name(Asks.dep.ask(was, hd)), M.dep.name(hd), ask_name(was, hd))
        : {Bool.and(D1.deps.miss(Asks.deps.ask(was, tl), _), D1.deps.once(Asks.deps.ask(was, tl)))
          == Bool.and(D1.deps.miss(tl, M.dep.name(hd)), D1.deps.once(tl)) : Bool}
      %Equal.sym(Bool, D1.deps.miss(Asks.deps.ask(was, tl), M.dep.name(hd)), D1.deps.miss(tl, M.dep.name(hd)),
        asks_miss(was, tl, M.dep.name(hd)))
        : {Bool.and(_, D1.deps.once(Asks.deps.ask(was, tl)))
          == Bool.and(D1.deps.miss(tl, M.dep.name(hd)), D1.deps.once(tl)) : Bool}
      Equal.cong(Bool, Bool, b => Bool.and(D1.deps.miss(tl, M.dep.name(hd)), b),
        D1.deps.once(Asks.deps.ask(was, tl)), D1.deps.once(tl), asks_once(was, tl))

# LAW: a search over one more dependency is a pick by its name
law find_at:
  for +own: M.Dep
  for rest: M.Dep
  for +key: String
  {M.find.at(own, rest, key) == M.find.pick(String.eq(M.dep.name(own), key), own, rest) : M.Dep}

def find_at(own, _rest, _key):
  match own:
    case M.Dep{_n, _h, _e, _s}:
      {==}

# LAW: a tool's ask keeps its name
law tool_ask_name:
  for tool: M.Cli
  {M.tool.name(Asks.tool.ask(tool)) == M.tool.name(tool) : String}

def tool_ask_name(tool):
  match tool:
    case M.Cli{_name, _entry, _bin, +src}:
      {==}

# LAW: so the tools' asks miss a name exactly when the tools do
law tool_asks_miss:
  for ts: List<&2, M.Cli>
  for +name: String
  {D1.tools.miss(Asks.tools.ask(ts), name) == D1.tools.miss(ts, name) : Bool}

def tool_asks_miss(ts, name):
  match ts:
    case []:
      {==}
    case M.Cli{+nn, _entry, _bin, +_src} <> +tl:
      Equal.cong(Bool, Bool, b => Bool.and(Bool.not(String.eq(name, nn)), b),
        D1.tools.miss(Asks.tools.ask(tl), name), D1.tools.miss(tl, name), tool_asks_miss(tl, name))

# LAW: and give each name once exactly when they do
law tool_asks_once:
  for ts: List<&2, M.Cli>
  {D1.tools.once(Asks.tools.ask(ts)) == D1.tools.once(ts) : Bool}

def tool_asks_once(ts):
  match ts:
    case []:
      {==}
    case M.Cli{+nn, _entry, _bin, +_src} <> +tl:
      %Equal.sym(Bool, D1.tools.miss(Asks.tools.ask(tl), nn), D1.tools.miss(tl, nn), tool_asks_miss(tl, nn))
        : {Bool.and(_, D1.tools.once(Asks.tools.ask(tl))) == Bool.and(D1.tools.miss(tl, nn), D1.tools.once(tl)) : Bool}
      Equal.cong(Bool, Bool, b => Bool.and(D1.tools.miss(tl, nn), b),
        D1.tools.once(Asks.tools.ask(tl)), D1.tools.once(tl), tool_asks_once(tl))

# LAW: every dependency, read from its ask and the ledger's own pins, is
# itself
law deps_back:
  for +was: List<&2, M.Dep>
  for ds: List<&2, M.Dep>
  for +ok: {Rend.deps.ok(ds) == True{} : Bool}
  for +once: {D1.deps.once(ds) == True{} : Bool}
  {Book.deps.fill("", Asks.deps.ask(was, ds), ds) == ds : List<&2, M.Dep>}

def deps_back(was, ds, ok, once):
  match ds:
    case []:
      {==}
    case M.Dep{+name, +hash, +entry, +src} <> +tl:
      +hd : M.Dep = M.Dep{name, hash, entry, src}
      +asked = Asks.dep.ask(was, hd)
      +asks = Asks.deps.ask(was, tl)
      +off = Eq.and.left(D1.deps.miss(tl, name), D1.deps.once(tl), once)
      %Equal.sym(String, M.dep.name(asked), name, ask_name(was, hd))
        : {Book.dep.fill("", asked, M.find(hd <> tl, _)) <> Book.deps.fill("", asks, hd <> tl) == hd <> tl
          : List<&2, M.Dep>}
      %Equal.sym(Bool, String.eq(name, name), True{}, Eq.string_eq_self(name))
        : {Book.dep.fill("", asked, M.find.pick(_, hd, M.find(tl, name))) <> Book.deps.fill("", asks, hd <> tl)
          == hd <> tl : List<&2, M.Dep>}
      %Equal.sym(M.Dep, Book.dep.fill("", asked, hd), hd,
        dep_back(was, hd, Eq.and.left(Rend.dep.ok(hd), Rend.deps.ok(tl), ok)))
        : {_ <> Book.deps.fill("", asks, hd <> tl) == hd <> tl : List<&2, M.Dep>}
      %Equal.sym(List<&2, M.Dep>, Book.deps.fill("", asks, hd <> tl), Book.deps.fill("", asks, tl),
        PLockPinsReadBack.fill_skip("", asks, name, hash, entry, src, tl,
          Equal.trans(Bool, D1.deps.miss(asks, name), D1.deps.miss(tl, name), True{}, asks_miss(was, tl, name), off)))
        : {hd <> _ == hd <> tl : List<&2, M.Dep>}
      Equal.cong(List<&2, M.Dep>, List<&2, M.Dep>, xs => hd <> xs, Book.deps.fill("", asks, tl), tl,
        deps_back(was, tl, Eq.and.right(Rend.dep.ok(hd), Rend.deps.ok(tl), ok),
          Eq.and.right(D1.deps.miss(tl, name), D1.deps.once(tl), once)))

# LAW: and so is every tool
law tools_back:
  for ts: List<&2, M.Cli>
  for +ok: {Rend.tools.ok(ts) == True{} : Bool}
  for +once: {D1.tools.once(ts) == True{} : Bool}
  {Book.tools.fill("", Asks.tools.ask(ts), ts) == ts : List<&2, M.Cli>}

def tools_back(ts, ok, once):
  match ts:
    case []:
      {==}
    case M.Cli{+name, +entry, +bin, +src} <> +tl:
      +hd : M.Cli = M.Cli{name, entry, bin, src}
      +asked = Asks.tool.ask(hd)
      +asks = Asks.tools.ask(tl)
      +off = Eq.and.left(D1.tools.miss(tl, name), D1.tools.once(tl), once)
      %Equal.sym(Bool, String.eq(name, name), True{}, Eq.string_eq_self(name))
        : {Book.tool.fill("", asked, M.tool.find.pick(_, hd, M.tool.find(tl, name)))
            <> Book.tools.fill("", asks, hd <> tl)
          == hd <> tl : List<&2, M.Cli>}
      %Equal.sym(M.Cli, Book.tool.fill("", asked, hd), hd,
        tool_back(hd, Eq.and.left(Rend.tool.ok(hd), Rend.tools.ok(tl), ok)))
        : {_ <> Book.tools.fill("", asks, hd <> tl) == hd <> tl : List<&2, M.Cli>}
      %Equal.sym(List<&2, M.Cli>, Book.tools.fill("", asks, hd <> tl), Book.tools.fill("", asks, tl),
        PLockPinsReadBack.tool_skip("", asks, name, entry, bin, src, tl,
          Equal.trans(Bool, D1.tools.miss(asks, name), D1.tools.miss(tl, name), True{}, tool_asks_miss(tl, name), off)))
        : {hd <> _ == hd <> tl : List<&2, M.Cli>}
      Equal.cong(List<&2, M.Cli>, List<&2, M.Cli>, xs => hd <> xs, Book.tools.fill("", asks, tl), tl,
        tools_back(tl, Eq.and.right(Rend.tool.ok(hd), Rend.tools.ok(tl), ok),
          Eq.and.right(D1.tools.miss(tl, name), D1.tools.once(tl), once)))

# ---------------------------------------------------------------------------
# the ledger

# LAW: a dependency that can be written holds its pin
law ok_whole:
  for src: M.Source
  for +hash: String
  for +eh: {Rend.hash.ok(src, hash) == True{} : Bool}
  {Bool.or(Book.is.member(src), Bool.not(String.is_empty(hash))) == True{} : Bool}

def ok_whole(src, hash, eh):
  match src:
    case M.Hub{_nv}:
      Eq.and.left(Bool.not(String.is_empty(hash)), Rend.clean(hash), eh)
    case M.Git{_url, _rev, _tag, _root, _nar, _vend}:
      Eq.and.left(Bool.not(String.is_empty(hash)), Rend.clean(hash), eh)
    case M.Member{_path, _nv}:
      {==}

# LAW: so none of a ledger that can be written is open
law none_open:
  for ds: List<&2, M.Dep>
  for +ok: {Rend.deps.ok(ds) == True{} : Bool}
  {Book.open(ds) == "" : String}

def none_open(ds, ok):
  match ds:
    case []:
      {==}
    case M.Dep{+name, +hash, +entry, +src} <> +tl:
      +hd : M.Dep = M.Dep{name, hash, entry, src}
      +fine = Eq.and.left(Rend.dep.ok(hd), Rend.deps.ok(tl), ok)
      %Equal.sym(Bool, Book.dep.whole(hd), True{}, ok_whole(src, hash,
        Eq.and.right(Rend.clean(name), Rend.hash.ok(src, hash),
          Eq.and.left(Bool.and(Rend.clean(name), Rend.hash.ok(src, hash)),
            Bool.and(Rend.clean(entry), Rend.source.ok(src)), fine))))
        : {Book.open.pick(_, name, Book.open(tl)) == "" : String}
      none_open(tl, Eq.and.right(Rend.dep.ok(hd), Rend.deps.ok(tl), ok))

# LAW: an entry that is clean is so when it is left out
law entry_clean:
  for given: Bool
  for +entry: String
  for ok: {Rend.clean(entry) == True{} : Bool}
  {Rend.clean(Asks.entry.ask(given, entry)) == True{} : Bool}

def entry_clean(given, _entry, ok):
  match given:
    case True{}:
      ok
    case False{}:
      {==}

# LAW: and so is a commit
law rev_clean:
  for untagged: Bool
  for +rev: String
  for ok: {Rend.clean(rev) == True{} : Bool}
  {Rend.clean(Asks.rev.ask(untagged, rev)) == True{} : Bool}

def rev_clean(untagged, _rev, ok):
  match untagged:
    case True{}:
      ok
    case False{}:
      {==}

# LAW: a git source's ask can be written when the source can
law git_sound:
  for +url: String
  for +rev: String
  for +tag: String
  for +root: String
  for +nar: String
  for +vend: Bool
  for +es: {Rend.source.ok(M.Git{url, rev, tag, root, nar, vend}) == True{} : Bool}
  {Rend.source.ok(M.Git{url, Asks.rev.ask(String.is_empty(tag), rev), tag, ".", "", vend}) == True{} : Bool}

def git_sound(url, rev, tag, root, nar, _vend, es):
  +arev = Asks.rev.ask(String.is_empty(tag), rev)
  +some = Bool.not(String.is_empty(url))
  +rooted = Bool.not(String.is_empty(root))
  +more = Bool.and(Rend.clean(tag), Bool.and(Rend.clean(root), Rend.clean(nar)))
  +pair = Bool.and(Rend.clean(url), Rend.clean(rev))
  +rest = Eq.and.right(Bool.and(some, rooted), Bool.and(pair, more), es)
  +ep = Eq.and.left(pair, more, rest)
  Str.and_true(Bool.and(some, True{}), Bool.and(Bool.and(Rend.clean(url), Rend.clean(arev)),
      Bool.and(Rend.clean(tag), True{})),
    Str.and_true(some, True{}, Eq.and.left(some, rooted, Eq.and.left(Bool.and(some, rooted), Bool.and(pair, more), es)),
      {==}),
    Str.and_true(Bool.and(Rend.clean(url), Rend.clean(arev)), Bool.and(Rend.clean(tag), True{}),
      Str.and_true(Rend.clean(url), Rend.clean(arev), Eq.and.left(Rend.clean(url), Rend.clean(rev), ep),
        rev_clean(String.is_empty(tag), rev, Eq.and.right(Rend.clean(url), Rend.clean(rev), ep))),
      Str.and_true(Rend.clean(tag), True{},
        Eq.and.left(Rend.clean(tag), Bool.and(Rend.clean(root), Rend.clean(nar)), Eq.and.right(pair, more, rest)),
        {==})))

# LAW: a hub package's ask can be written when its section can
law hub_sound:
  for nv: String
  for +name: String
  for +hash: String
  for +entry: String
  for +en: {Rend.clean(name) == True{} : Bool}
  for +eh: {Rend.clean(hash) == True{} : Bool}
  for +ee: {Rend.clean(entry) == True{} : Bool}
  for +es: {Rend.clean(nv) == True{} : Bool}
  {D2.dep.sound(Asks.hub.ask(String.is_empty(nv), nv, name, hash, entry)) == True{} : Bool}

def hub_sound(nv, name, hash, entry, en, eh, ee, es):
  match nv:
    case SNil{}:
      Str.and_true(Bool.and(Rend.clean(name), Rend.clean(hash)), Bool.and(Rend.clean(entry), True{}),
        Str.and_true(Rend.clean(name), Rend.clean(hash), en, eh),
        Str.and_true(Rend.clean(entry), True{}, ee, {==}))
    case SCon{+c, +cs}:
      Str.and_true(Bool.and(Rend.clean(name), True{}), Rend.clean(SCon{c, cs}),
        Str.and_true(Rend.clean(name), True{}, en, {==}), es)

# LAW: so any section's can
law ask_sound.src:
  for src: M.Source
  for +was: List<&2, M.Dep>
  for +name: String
  for +hash: String
  for +entry: String
  for +en: {Rend.clean(name) == True{} : Bool}
  for +eh: {Rend.hash.ok(src, hash) == True{} : Bool}
  for +ee: {Rend.clean(entry) == True{} : Bool}
  for +es: {Rend.source.ok(src) == True{} : Bool}
  {D2.dep.sound(Asks.dep.ask(was, M.Dep{name, hash, entry, src})) == True{} : Bool}

def ask_sound.src(src, was, name, hash, entry, en, eh, ee, es):
  match src:
    case M.Hub{+nv}:
      hub_sound(nv, name, hash, entry, en,
        Eq.and.right(Bool.not(String.is_empty(hash)), Rend.clean(hash), eh), ee, es)
    case M.Git{+url, +rev, +tag, +root, +nar, +vend}:
      +ae = Asks.entry.ask(Asks.gave(was, name), entry)
      +asrc : M.Source = M.Git{url, Asks.rev.ask(String.is_empty(tag), rev), tag, ".", "", vend}
      Str.and_true(Bool.and(Rend.clean(name), True{}), Bool.and(Rend.clean(ae), Rend.source.ok(asrc)),
        Str.and_true(Rend.clean(name), True{}, en, {==}),
        Str.and_true(Rend.clean(ae), Rend.source.ok(asrc), entry_clean(Asks.gave(was, name), entry, ee),
          git_sound(url, rev, tag, root, nar, vend, es)))
    case M.Member{+path, +nv}:
      Str.and_true(Bool.and(Rend.clean(name), Rend.clean(hash)),
        Bool.and(Rend.clean(entry), Rend.source.ok(M.Member{path, nv})),
        Str.and_true(Rend.clean(name), Rend.clean(hash), en, eh),
        Str.and_true(Rend.clean(entry), Rend.source.ok(M.Member{path, nv}), ee, es))

# LAW: a section's ask can be written when the section can
law ask_sound:
  for +was: List<&2, M.Dep>
  for dep: M.Dep
  for +ok: {Rend.dep.ok(dep) == True{} : Bool}
  {D2.dep.sound(Asks.dep.ask(was, dep)) == True{} : Bool}

def ask_sound(was, dep, ok):
  match dep:
    case M.Dep{+name, +hash, +entry, +src}:
      +head = Bool.and(Rend.clean(name), Rend.hash.ok(src, hash))
      +tail = Bool.and(Rend.clean(entry), Rend.source.ok(src))
      ask_sound.src(src, was, name, hash, entry,
        Eq.and.left(Rend.clean(name), Rend.hash.ok(src, hash), Eq.and.left(head, tail, ok)),
        Eq.and.right(Rend.clean(name), Rend.hash.ok(src, hash), Eq.and.left(head, tail, ok)),
        Eq.and.left(Rend.clean(entry), Rend.source.ok(src), Eq.and.right(head, tail, ok)),
        Eq.and.right(Rend.clean(entry), Rend.source.ok(src), Eq.and.right(head, tail, ok)))

# LAW: and so for every dependency
law asks_sound:
  for +was: List<&2, M.Dep>
  for ds: List<&2, M.Dep>
  for +ok: {Rend.deps.ok(ds) == True{} : Bool}
  {D2.deps.sound(Asks.deps.ask(was, ds)) == True{} : Bool}

def asks_sound(was, ds, ok):
  match ds:
    case []:
      {==}
    case +hd <> +tl:
      Str.and_true(D2.dep.sound(Asks.dep.ask(was, hd)), D2.deps.sound(Asks.deps.ask(was, tl)),
        ask_sound(was, hd, Eq.and.left(Rend.dep.ok(hd), Rend.deps.ok(tl), ok)),
        asks_sound(was, tl, Eq.and.right(Rend.dep.ok(hd), Rend.deps.ok(tl), ok)))

# LAW: a tool's source's ask can be written when the source can
law tool_src_sound:
  for own: Bool
  for src: M.Source
  for +ok: {Rend.tool.src.ok(src) == True{} : Bool}
  {Rend.tool.src.ok(Asks.tool.src(own, src)) == True{} : Bool}

def tool_src_sound(own, src, ok):
  match own src:
    case False{} _:
      ok
    case True{} M.Hub{_nv}:
      ok
    case True{} M.Git{+url, +rev, +tag, +root, +nar, +vend}:
      git_sound(url, rev, tag, root, nar, vend, ok)
    case True{} M.Member{_path, _nv}:
      ok

# LAW: and so for every tool
law tools_sound:
  for ts: List<&2, M.Cli>
  for +ok: {Rend.tools.ok(ts) == True{} : Bool}
  {Rend.tools.ok(Asks.tools.ask(ts)) == True{} : Bool}

def tools_sound(ts, ok):
  match ts:
    case []:
      {==}
    case M.Cli{+name, +entry, +bin, +src} <> +tl:
      +hd : M.Cli = M.Cli{name, entry, bin, src}
      +words = Bool.and(Rend.clean(entry), Rend.clean(bin))
      +fine = Eq.and.left(Rend.tool.ok(hd), Rend.tools.ok(tl), ok)
      +rest = Eq.and.right(Rend.clean(name), Bool.and(words, Rend.tool.src.ok(src)), fine)
      +asrc = Asks.tool.src(Book.source.whole(src), src)
      Str.and_true(Rend.tool.ok(Asks.tool.ask(hd)), Rend.tools.ok(Asks.tools.ask(tl)),
        Str.and_true(Rend.clean(name), Bool.and(words, Rend.tool.src.ok(asrc)),
          Eq.and.left(Rend.clean(name), Bool.and(words, Rend.tool.src.ok(src)), fine),
          Str.and_true(words, Rend.tool.src.ok(asrc), Eq.and.left(words, Rend.tool.src.ok(src), rest),
            tool_src_sound(Book.source.whole(src), src, Eq.and.right(words, Rend.tool.src.ok(src), rest)))),
        tools_sound(tl, Eq.and.right(Rend.tool.ok(hd), Rend.tools.ok(tl), ok)))

# LAW: so the text of a renderable ledger's asks can say what they do
law ledger_sound:
  for +was: List<&2, M.Dep>
  for mm: M.Manifest
  for +fit: {Rend.renderable(mm) == True{} : Bool}
  {D2.sound(Asks.ledger(was, mm)) == True{} : Bool}

def ledger_sound(was, mm, fit):
  match mm:
    case M.Manifest{+name, +entry, +bin, +hub, +pa, +pv, +ds, +ts}:
      +own = Bool.and(Bool.and(Rend.clean(name), Rend.clean(entry)), Bool.and(Rend.clean(bin), Rend.clean(hub)))
      +pub = Bool.and(Rend.clean(pa), Rend.clean(pv))
      +pins = Bool.and(Rend.deps.ok(ds), Rend.tools.ok(ts))
      +asks = Bool.and(D2.deps.sound(Asks.deps.ask(was, ds)), Rend.tools.ok(Asks.tools.ask(ts)))
      +rest = Eq.and.right(own, Bool.and(pub, pins), fit)
      +ep = Eq.and.right(pub, pins, rest)
      Str.and_true(own, Bool.and(pub, asks), Eq.and.left(own, Bool.and(pub, pins), fit),
        Str.and_true(pub, asks, Eq.and.left(pub, pins, rest),
          Str.and_true(D2.deps.sound(Asks.deps.ask(was, ds)), Rend.tools.ok(Asks.tools.ask(ts)),
            asks_sound(was, ds, Eq.and.left(Rend.deps.ok(ds), Rend.tools.ok(ts), ep)),
            tools_sound(ts, Eq.and.right(Rend.deps.ok(ds), Rend.tools.ok(ts), ep)))))

# LAW: and names each of its sections once exactly when the ledger does
law ledger_once:
  for +was: List<&2, M.Dep>
  for mm: M.Manifest
  {D1.once(M.Good{Asks.ledger(was, mm)}) == D1.once(M.Good{mm}) : Bool}

def ledger_once(was, mm):
  match mm:
    case M.Manifest{_name, _entry, _bin, _hub, _pa, _pv, +ds, +ts}:
      %Equal.sym(Bool, D1.deps.once(Asks.deps.ask(was, ds)), D1.deps.once(ds), asks_once(was, ds))
        : {Bool.and(_, D1.tools.once(Asks.tools.ask(ts))) == Bool.and(D1.deps.once(ds), D1.tools.once(ts)) : Bool}
      Equal.cong(Bool, Bool, b => Bool.and(D1.deps.once(ds), b), D1.tools.once(Asks.tools.ask(ts)), D1.tools.once(ts),
        tool_asks_once(ts))

# LAW: a ledger's asks with its pins are the ledger
law ledger_back:
  for +was: List<&2, M.Dep>
  for mm: M.Manifest
  for +fit: {Rend.renderable(mm) == True{} : Bool}
  for +once: {D1.once(M.Good{mm}) == True{} : Bool}
  {Book.pinned("", M.Good{Asks.ledger(was, mm)}, L.pins(M.Good{mm})) == M.Good{mm} : M.Read}

def ledger_back(was, mm, fit, once):
  match mm:
    case M.Manifest{+name, +entry, +bin, +hub, +pa, +pv, +ds, +ts}:
      +own = Bool.and(Bool.and(Rend.clean(name), Rend.clean(entry)), Bool.and(Rend.clean(bin), Rend.clean(hub)))
      +pub = Bool.and(Rend.clean(pa), Rend.clean(pv))
      +pins = Bool.and(Rend.deps.ok(ds), Rend.tools.ok(ts))
      +ep = Eq.and.right(pub, pins, Eq.and.right(own, Bool.and(pub, pins), fit))
      +ed = Eq.and.left(Rend.deps.ok(ds), Rend.tools.ok(ts), ep)
      %Equal.sym(List<&2, M.Cli>, Book.tools.fill("", Asks.tools.ask(ts), ts), ts,
        tools_back(ts, Eq.and.right(Rend.deps.ok(ds), Rend.tools.ok(ts), ep),
          Eq.and.right(D1.deps.once(ds), D1.tools.once(ts), once)))
        : {Book.settle(M.Manifest{name, entry, bin, hub, pa, pv, Book.deps.fill("", Asks.deps.ask(was, ds), ds), _})
          == M.Good{M.Manifest{name, entry, bin, hub, pa, pv, ds, ts}} : M.Read}
      %Equal.sym(List<&2, M.Dep>, Book.deps.fill("", Asks.deps.ask(was, ds), ds), ds,
        deps_back(was, ds, ed, Eq.and.left(D1.deps.once(ds), D1.tools.once(ts), once)))
        : {Book.settle(M.Manifest{name, entry, bin, hub, pa, pv, _, ts})
          == M.Good{M.Manifest{name, entry, bin, hub, pa, pv, ds, ts}} : M.Read}
      %Equal.sym(String, Book.open(ds), "", none_open(ds, ed))
        : {Book.settle.go(String.is_empty(_), _, M.Manifest{name, entry, bin, hub, pa, pv, ds, ts})
          == M.Good{M.Manifest{name, entry, bin, hub, pa, pv, ds, ts}} : M.Read}
      {==}
