# proofs of laws/UnwritableValueRefused.bend
import Base
import emerging-eztoml@0.11.0.0/main.bend as E
import ../src/ledger/manifest.bend as M
import ../src/ledger/render.bend as Rend
import ../src/ledger/sections.bend as S
import ../src/toml/toml.bend as T
import ../src/check/eq.bend as Eq
import ../src/check/str.bend as Str
import ../src/pub/blurb.bend as B
import ../src/init/plan.bend as IP
import ../src/lock/plan.bend as P
import ../src/ws/workspace.bend as W
import ../laws/UnwritableValueRefused.bend as Laws

# a text holding such a character is not clean
def stops(
  pre: String,
  +ch: Char,
  +post: String,
  +stop: {Laws.unfit(ch) == True{} : Bool}
) -> {M.clean(pre ++ SCon{ch, post}) == False{} : Bool}:
  match pre:
    case SNil{}:
      %Equal.sym(Bool, M.char.bad(ch), True{}, stop) :
        {Bool.and(Bool.not(_), M.clean(post)) == False{} : Bool}
      {==}
    case SCon{h, t}:
      %Equal.sym(Bool, M.clean(t ++ SCon{ch, post}), False{}, stops(t, ch, post, stop)) :
        {Bool.and(Bool.not(M.char.bad(h)), _) == False{} : Bool}
      Str.and_false(Bool.not(M.char.bad(h)))

def Laws.clean_refuses(pre, ch, post, stop):
  stops(pre, ch, post, stop)

def Laws.lock_refuses(pre, ch, post, stop):
  stops(pre, ch, post, stop)

# a reason that is none has none first
def first.left(why: String, rest: String, ev: {S.first(why, rest) == "" : String}) -> {why == "" : String}:
  match why:
    case SNil{}:
      {==}
    case SCon{h, t}:
      ev

# and none further on
def first.right(why: String, rest: String, ev: {S.first(why, rest) == "" : String}) -> {rest == "" : String}:
  match why:
    case SNil{}:
      ev
    case SCon{h, t}:
      Eq.bit.absurd(&2, {rest == "" : String},
        Equal.cong(String, Bool, s => String.is_empty(s), SCon{h, t}, "", ev))

# a value nothing was said of is clean
def said.ok(
  ok: Bool,
  h: Char,
  t: String,
  ev: {Bool.pick(String, ok, "", SCon{h, t}) == "" : String}
) -> {ok == True{} : Bool}:
  match ok:
    case True{}:
      {==}
    case False{}:
      Eq.bit.absurd(&2, {False{} == True{} : Bool},
        Equal.cong(String, Bool, s => String.is_empty(s), SCon{h, t}, "", ev))

# the same, of a value in its place
def at.ok(
  +label: String,
  +text: String,
  ev: {M.odd.at(label, text) == "" : String}
) -> {M.clean(text) == True{} : Bool}:
  said.ok(M.clean(text), 'e',
    "z: " ++ label ++ " in ez.toml holds a quote, a backslash or a control character, which ez cannot write back", ev)

# a value and what follows it, both clean
def step(
  +label: String,
  +text: String,
  +rest: String,
  +goal: Bool,
  +ev: {S.first(M.odd.at(label, text), rest) == "" : String},
  more: {rest == "" : String} -> {goal == True{} : Bool}
) -> {Bool.and(M.clean(text), goal) == True{} : Bool}:
  Str.and_true(M.clean(text), goal,
    at.ok(label, text, first.left(M.odd.at(label, text), rest, ev)),
    more(first.right(M.odd.at(label, text), rest, ev)))

# a source nothing was said of is clean
def src.ok(
  +at: String,
  src: M.Source,
  +ev: {M.odd.src(at, src) == "" : String}
) -> {Laws.clean.src(src) == True{} : Bool}:
  match src:
    case M.Hub{named}:
      at.ok(at ++ "hub", named, ev)
    case M.Git{+url, +rev, +tag, +root, +nar, _vend}:
      +e4 : {S.first(M.odd.at(at ++ "root", root), M.odd.at(at ++ "narHash", nar)) == "" : String} =
        first.right(M.odd.at(at ++ "tag", tag), S.first(M.odd.at(at ++ "root", root), M.odd.at(at ++ "narHash", nar)),
          first.right(M.odd.at(at ++ "rev", rev), S.first(M.odd.at(at ++ "tag", tag),
              S.first(M.odd.at(at ++ "root", root), M.odd.at(at ++ "narHash", nar))),
            first.right(M.odd.at(at ++ "git", url), S.first(M.odd.at(at ++ "rev", rev), S.first(M.odd.at(at ++ "tag",
              tag),
                S.first(M.odd.at(at ++ "root", root), M.odd.at(at ++ "narHash", nar)))), ev)))
      +e1 : {S.first(M.odd.at(at ++ "rev", rev), S.first(M.odd.at(at ++ "tag", tag),
          S.first(M.odd.at(at ++ "root", root), M.odd.at(at ++ "narHash", nar)))) == "" : String} =
        first.right(M.odd.at(at ++ "git", url), S.first(M.odd.at(at ++ "rev", rev), S.first(M.odd.at(at ++ "tag", tag),
          S.first(M.odd.at(at ++ "root", root), M.odd.at(at ++ "narHash", nar)))), ev)
      Str.and_true(Bool.and(M.clean(url), M.clean(rev)),
        Bool.and(M.clean(tag), Bool.and(M.clean(root), M.clean(nar))),
        Str.and_true(M.clean(url), M.clean(rev),
          at.ok(at ++ "git", url, first.left(M.odd.at(at ++ "git", url), S.first(M.odd.at(at ++ "rev", rev),
            S.first(M.odd.at(at ++ "tag", tag), S.first(M.odd.at(at ++ "root", root), M.odd.at(at ++ "narHash",
              nar)))), ev)),
          at.ok(at ++ "rev", rev, first.left(M.odd.at(at ++ "rev", rev), S.first(M.odd.at(at ++ "tag", tag),
            S.first(M.odd.at(at ++ "root", root), M.odd.at(at ++ "narHash", nar))), e1))),
        step(at ++ "tag", tag, S.first(M.odd.at(at ++ "root", root), M.odd.at(at ++ "narHash", nar)),
          Bool.and(M.clean(root), M.clean(nar)),
          first.right(M.odd.at(at ++ "rev", rev), S.first(M.odd.at(at ++ "tag", tag),
              S.first(M.odd.at(at ++ "root", root), M.odd.at(at ++ "narHash", nar))), e1),
          _q4 => step(at ++ "root", root, M.odd.at(at ++ "narHash", nar), M.clean(nar), e4,
            q5 => at.ok(at ++ "narHash", nar, q5))))
    case M.Member{+path, +named}:
      step(at ++ "path", path, M.odd.at(at ++ "hub", named), M.clean(named), ev,
        q => at.ok(at ++ "hub", named, q))

# every dependency nothing was said of is clean
def deps.ok(ds: List<&2, M.Dep>, +ev: {M.odd.deps(ds) == "" : String}) -> {Laws.clean.deps(ds) == True{} : Bool}:
  match ds:
    case []:
      {==}
    case M.Dep{+name, +hash, +entry, +src} <> +tl:
      +at = "[deps." ++ name ++ "] "
      +r3 = S.first(M.odd.src(at, src), M.odd.deps(tl))
      +r2 = S.first(M.odd.at(at ++ "entry", entry), r3)
      +r1 = S.first(M.odd.at(at ++ "hash", hash), r2)
      +e1 : {r1 == "" : String} = first.right(M.odd.at("a name under [deps]", name), r1, ev)
      +e2 : {r2 == "" : String} = first.right(M.odd.at(at ++ "hash", hash), r2, e1)
      +e3 : {r3 == "" : String} = first.right(M.odd.at(at ++ "entry", entry), r3, e2)
      Str.and_true(Bool.and(Bool.and(M.clean(name), M.clean(hash)), Bool.and(M.clean(entry), Laws.clean.src(src))),
        Laws.clean.deps(tl),
        Str.and_true(Bool.and(M.clean(name), M.clean(hash)), Bool.and(M.clean(entry), Laws.clean.src(src)),
          Str.and_true(M.clean(name), M.clean(hash),
            at.ok("a name under [deps]", name, first.left(M.odd.at("a name under [deps]", name), r1, ev)),
            at.ok(at ++ "hash", hash, first.left(M.odd.at(at ++ "hash", hash), r2, e1))),
          Str.and_true(M.clean(entry), Laws.clean.src(src),
            at.ok(at ++ "entry", entry, first.left(M.odd.at(at ++ "entry", entry), r3, e2)),
            src.ok(at, src, first.left(M.odd.src(at, src), M.odd.deps(tl), e3)))),
        deps.ok(tl, first.right(M.odd.src(at, src), M.odd.deps(tl), e3)))

# and every pinned CLI
def tools.ok(
  ts: List<&2, M.Cli>,
  +ev: {M.odd.tools(ts) == "" : String}
) -> {Laws.clean.tools(ts) == True{} : Bool}:
  match ts:
    case []:
      {==}
    case M.Cli{+name, +entry, +bin, +src} <> +tl:
      +at = "[tools." ++ name ++ "] "
      +r3 = S.first(M.odd.src(at, src), M.odd.tools(tl))
      +r2 = S.first(M.odd.at(at ++ "bin", bin), r3)
      +r1 = S.first(M.odd.at(at ++ "entry", entry), r2)
      +e1 : {r1 == "" : String} = first.right(M.odd.at("a name under [tools]", name), r1, ev)
      +e2 : {r2 == "" : String} = first.right(M.odd.at(at ++ "entry", entry), r2, e1)
      +e3 : {r3 == "" : String} = first.right(M.odd.at(at ++ "bin", bin), r3, e2)
      Str.and_true(Bool.and(Bool.and(M.clean(name), M.clean(entry)), Bool.and(M.clean(bin), Laws.clean.src(src))),
        Laws.clean.tools(tl),
        Str.and_true(Bool.and(M.clean(name), M.clean(entry)), Bool.and(M.clean(bin), Laws.clean.src(src)),
          Str.and_true(M.clean(name), M.clean(entry),
            at.ok("a name under [tools]", name, first.left(M.odd.at("a name under [tools]", name), r1, ev)),
            at.ok(at ++ "entry", entry, first.left(M.odd.at(at ++ "entry", entry), r2, e1))),
          Str.and_true(M.clean(bin), Laws.clean.src(src),
            at.ok(at ++ "bin", bin, first.left(M.odd.at(at ++ "bin", bin), r3, e2)),
            src.ok(at, src, first.left(M.odd.src(at, src), M.odd.tools(tl), e3)))),
        tools.ok(tl, first.right(M.odd.src(at, src), M.odd.tools(tl), e3)))

# a ledger nothing was said of is quiet
def quiet.of(mm: M.Manifest, +ev: {M.odd(mm) == "" : String}) -> {Laws.quiet(mm) == True{} : Bool}:
  match mm:
    case M.Manifest{+n, +e, +b, +h, +pa, +pv, +ds, +ts}:
      +r6 = S.first(M.odd.deps(ds), M.odd.tools(ts))
      +r5 = S.first(M.odd.at("[package] version", pv), r6)
      +r4 = S.first(M.odd.at("[package] publish-as", pa), r5)
      +r3 = S.first(M.odd.at("[package] hub", h), r4)
      +r2 = S.first(M.odd.at("[package] bin", b), r3)
      +r1 = S.first(M.odd.at("[package] entry", e), r2)
      +e1 : {r1 == "" : String} = first.right(M.odd.at("[package] name", n), r1, ev)
      +e2 : {r2 == "" : String} = first.right(M.odd.at("[package] entry", e), r2, e1)
      +e3 : {r3 == "" : String} = first.right(M.odd.at("[package] bin", b), r3, e2)
      +e4 : {r4 == "" : String} = first.right(M.odd.at("[package] hub", h), r4, e3)
      +e5 : {r5 == "" : String} = first.right(M.odd.at("[package] publish-as", pa), r5, e4)
      +e6 : {r6 == "" : String} = first.right(M.odd.at("[package] version", pv), r6, e5)
      Str.and_true(Bool.and(Bool.and(M.clean(n), M.clean(e)), Bool.and(M.clean(b), M.clean(h))),
        Bool.and(Bool.and(M.clean(pa), M.clean(pv)), Bool.and(Laws.clean.deps(ds), Laws.clean.tools(ts))),
        Str.and_true(Bool.and(M.clean(n), M.clean(e)), Bool.and(M.clean(b), M.clean(h)),
          Str.and_true(M.clean(n), M.clean(e),
            at.ok("[package] name", n, first.left(M.odd.at("[package] name", n), r1, ev)),
            at.ok("[package] entry", e, first.left(M.odd.at("[package] entry", e), r2, e1))),
          Str.and_true(M.clean(b), M.clean(h),
            at.ok("[package] bin", b, first.left(M.odd.at("[package] bin", b), r3, e2)),
            at.ok("[package] hub", h, first.left(M.odd.at("[package] hub", h), r4, e3)))),
        Str.and_true(Bool.and(M.clean(pa), M.clean(pv)), Bool.and(Laws.clean.deps(ds), Laws.clean.tools(ts)),
          Str.and_true(M.clean(pa), M.clean(pv),
            at.ok("[package] publish-as", pa, first.left(M.odd.at("[package] publish-as", pa), r5, e4)),
            at.ok("[package] version", pv, first.left(M.odd.at("[package] version", pv), r6, e5))),
          Str.and_true(Laws.clean.deps(ds), Laws.clean.tools(ts),
            deps.ok(ds, first.left(M.odd.deps(ds), M.odd.tools(ts), e6)),
            tools.ok(ts, first.right(M.odd.deps(ds), M.odd.tools(ts), e6)))))

# the ledger a read holds, or the one given
def got(rd: M.Read, or: M.Manifest) -> M.Manifest:
  match rd:
    case M.Good{mm}:
      mm
    case M.Bad{_why}:
      or

# whether a ledger was read
def is.good(rd: M.Read) -> Bool:
  match rd:
    case M.Good{_mm}:
      True{}
    case M.Bad{_why}:
      False{}

# a good ledger that was told came from itself, with nothing said of it
def told.good(
  why: String,
  +man: M.Manifest,
  +mm: M.Manifest,
  es: {M.odd(man) == why : String},
  ev: {M.told.why(why, man) == M.Good{mm} : M.Read}
) -> {Laws.quiet(mm) == True{} : Bool}:
  match why:
    case SNil{}:
      %Equal.cong(M.Read, M.Manifest, rd => got(rd, man), M.Good{man}, M.Good{mm}, ev) :
        {Laws.quiet(_) == True{} : Bool}
      quiet.of(man, es)
    case SCon{h, t}:
      Eq.bit.absurd(&2, {Laws.quiet(mm) == True{} : Bool},
        Equal.cong(M.Read, Bool, rd => is.good(rd), M.Bad{SCon{h, t}}, M.Good{mm}, ev))

# whatever is told as good is quiet
def told.quiet(
  rd: M.Read,
  +mm: M.Manifest,
  ev: {M.told(rd) == M.Good{mm} : M.Read}
) -> {Laws.quiet(mm) == True{} : Bool}:
  match rd:
    case M.Bad{why}:
      Eq.bit.absurd(&2, {Laws.quiet(mm) == True{} : Bool},
        Equal.cong(M.Read, Bool, r => is.good(r), M.Bad{why}, M.Good{mm}, ev))
    case M.Good{+man}:
      told.good(M.odd(man), man, mm, {==}, ev)

def Laws.read_holds_only_clean(text, mm, ev):
  +doc = E.parse(text)
  told.quiet(M.parse.go(T.parse.of(doc), S.strays(E.root(doc))), mm, ev)

# a ledger whose name is not clean is not one ez writes
def bad.name(
  +n: String,
  +e: String,
  ev: {Rend.clean(n) == False{} : Bool}
) -> {Rend.renderable(IP.model(n, e)) == False{} : Bool}:
  %Equal.sym(Bool, Rend.clean(n), False{}, ev) :
    {Bool.and(Bool.and(Bool.and(_, Rend.clean(e)), Bool.and(Rend.clean(""), Rend.clean(""))),
      Bool.and(Bool.and(Rend.clean(""), Rend.clean("")), Bool.and(Rend.deps.ok([]), Rend.tools.ok([])))) ==
        False{} : Bool}
  {==}

# nor one whose entry is not
def bad.entry(
  +n: String,
  +e: String,
  ev: {Rend.clean(e) == False{} : Bool}
) -> {Rend.renderable(IP.model(n, e)) == False{} : Bool}:
  %Equal.sym(Bool, Rend.clean(e), False{}, ev) :
    {Bool.and(Bool.and(Bool.and(Rend.clean(n), _), Bool.and(Rend.clean(""), Rend.clean(""))),
      Bool.and(Bool.and(Rend.clean(""), Rend.clean("")), Bool.and(Rend.deps.ok([]), Rend.tools.ok([])))) ==
        False{} : Bool}
  %Equal.sym(Bool, Bool.and(Rend.clean(n), False{}), False{}, Str.and_false(Rend.clean(n))) :
    {Bool.and(Bool.and(_, Bool.and(Rend.clean(""), Rend.clean(""))),
      Bool.and(Bool.and(Rend.clean(""), Rend.clean("")), Bool.and(Rend.deps.ok([]), Rend.tools.ok([])))) ==
        False{} : Bool}
  {==}

# a new project whose ledger ez does not write is refused, with no effect
def unfit(
  +n: String,
  +e: String,
  +desc: String,
  +ignore: Maybe<&2, String>,
  +main: Maybe<&2, String>,
  +lib: Maybe<&2, String>,
  +ev: {Rend.renderable(IP.model(n, e)) == False{} : Bool}
) -> {IP.plan.new(IP.fits(n, e, desc), n, e, desc, ignore, main, lib)
  == P.Plan{[], P.Refused{Rend.unrenderable()}} : P.Plan}:
  %Equal.sym(Bool, Rend.renderable(IP.model(n, e)), False{}, ev) :
    {IP.plan.new(Bool.and(_, Bool.not(B.has.nl(IP.header(n, desc)))), n, e, desc, ignore, main, lib)
      == P.Plan{[], P.Refused{Rend.unrenderable()}} : P.Plan}
  %Equal.sym(Bool, Rend.renderable(IP.model(n, e)), False{}, ev) :
    {P.Plan{[], P.Refused{Bool.pick(String, _,
        "ez: a description is one line, the first line of the entry, and this one holds a newline",
        Rend.unrenderable())}} == P.Plan{[], P.Refused{Rend.unrenderable()}} : P.Plan}
  {==}

def Laws.init_refuses_unfit_name(name, entry, desc, ignore, main, lib, pre, ch, post, stop, has):
  +n = IP.name.or(name)
  +e = IP.entry.or(entry)
  unfit(n, e, desc, ignore, main, lib, bad.name(n, e,
    Equal.trans(Bool, Rend.clean(n), Rend.clean(pre ++ SCon{ch, post}), False{},
      Equal.cong(String, Bool, t => Rend.clean(t), n, pre ++ SCon{ch, post}, has),
      Laws.clean_refuses(pre, ch, post, stop))))

def Laws.init_refuses_unfit_entry(name, entry, desc, ignore, main, lib, pre, ch, post, stop, has):
  +n = IP.name.or(name)
  +e = IP.entry.or(entry)
  unfit(n, e, desc, ignore, main, lib, bad.entry(n, e,
    Equal.trans(Bool, Rend.clean(e), Rend.clean(pre ++ SCon{ch, post}), False{},
      Equal.cong(String, Bool, t => Rend.clean(t), e, pre ++ SCon{ch, post}, has),
      Laws.clean_refuses(pre, ch, post, stop))))

# the law's walk of a list is the reader's of a `[workspace]` array
def all.same(ts: List<&2, String>) -> {Laws.clean.all(ts) == W.clean.all(ts) : Bool}:
  match ts:
    case []:
      {==}
    case +hd <> tl:
      Equal.cong(Bool, Bool, rest => Bool.and(M.clean(hd), rest), Laws.clean.all(tl), W.clean.all(tl), all.same(tl))

# whether a table read is one
def is.root(rd: W.Read) -> Bool:
  match rd:
    case W.Root{_spec}:
      True{}
    case _:
      False{}

# a table that was read had both arrays judged fit
def both(
  members: Bool,
  exclude: Bool,
  +ms: List<&2, String>,
  +ex: List<&2, String>,
  +sh: List<&2, M.Dep>,
  +spec: W.Spec,
  ev: {W.table.clean(members, exclude, ms, ex, sh) == W.Root{spec} : W.Read}
) -> {Bool.and(members, exclude) == True{} : Bool}:
  match members:
    case False{}:
      Eq.bit.absurd(&2, {False{} == True{} : Bool},
        Equal.cong(W.Read, Bool, rd => is.root(rd), W.table.clean(False{}, exclude, ms, ex, sh), W.Root{spec}, ev))
    case True{}:
      match exclude:
        case True{}:
          {==}
        case False{}:
          Eq.bit.absurd(&2, {False{} == True{} : Bool},
            Equal.cong(W.Read, Bool, rd => is.root(rd), W.table.clean(True{}, False{}, ms, ex, sh), W.Root{spec}, ev))

def Laws.workspace_holds_only_clean(ms, ex, sh, spec, ev):
  %Equal.sym(Bool, Laws.clean.all(ms), W.clean.all(ms), all.same(ms)) :
    {Bool.and(_, Laws.clean.all(ex)) == True{} : Bool}
  %Equal.sym(Bool, Laws.clean.all(ex), W.clean.all(ex), all.same(ex)) :
    {Bool.and(W.clean.all(ms), _) == True{} : Bool}
  both(W.clean.all(ms), W.clean.all(ex), ms, ex, sh, spec, ev)
