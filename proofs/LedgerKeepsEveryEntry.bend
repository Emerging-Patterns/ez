# proofs of laws/LedgerKeepsEveryEntry.bend
import Base
import emerging-eztoml@0.11.0.0/main.bend as E
import ../src/toml/toml.bend as T
import ../src/ledger/manifest.bend as M
import ../src/ledger/sections.bend as S
import ../src/check/eq.bend as Eq
import ../src/check/str.bend as Str
import ../laws/LedgerKeepsEveryEntry.bend as Laws

# whether a ledger was read
def is.good(rd: M.Read) -> Bool:
  match rd:
    case M.Good{_mm}:
      True{}
    case M.Bad{_why}:
      False{}

# a ledger read from a reason and sections had none
def read_clean(
  +bad: String,
  +stray: String,
  +ss: List<&2, T.Sect>,
  +mm: M.Manifest,
  ev: {M.told(M.read.go(String.is_empty(S.first(bad, stray)), S.first(bad, stray), ss)) == M.Good{mm} : M.Read}
) -> {stray == "" : String}:
  match bad:
    case SNil{}:
      match stray:
        case SNil{}:
          {==}
        case SCon{h, t}:
          Eq.bit.absurd(&2, {SCon{h, t} == "" : String},
            Equal.cong(M.Read, Bool, rd => is.good(rd), M.Bad{SCon{h, t}}, M.Good{mm}, ev))
    case SCon{h, t}:
      Eq.bit.absurd(&2, {stray == "" : String},
        Equal.cong(M.Read, Bool, rd => is.good(rd), M.Bad{SCon{h, t}}, M.Good{mm}, ev))

def Laws.read_holds_no_stray(text, mm, ev):
  +doc = E.parse(text)
  read_clean(E.bad(doc), S.strays(E.root(doc)), T.sects(T.parse.of(doc)), mm, ev)

def Laws.stray_refused(text, ch, more, es, ev):
  +doc = E.parse(text)
  Equal.trans(M.Read, M.parse(text), M.told(M.read(S.first("", SCon{ch, more}), T.sects(T.parse.of(doc)))),
    M.Bad{SCon{ch, more}},
    Equal.trans(M.Read, M.parse(text), M.told(M.read(S.first("", S.strays(E.root(doc))), T.sects(T.parse.of(doc)))),
      M.told(M.read(S.first("", SCon{ch, more}), T.sects(T.parse.of(doc)))),
      Equal.cong(String, M.Read, bb => M.told(M.read(S.first(bb, S.strays(E.root(doc))), T.sects(T.parse.of(doc)))),
        E.bad(doc), "", es),
      Equal.cong(String, M.Read, ww => M.told(M.read(S.first("", ww), T.sects(T.parse.of(doc)))),
        S.strays(E.root(doc)), SCon{ch, more}, ev)),
    {==})

def Laws.deps_key_judged(_val, _tl):
  {==}

def Laws.tools_key_judged(_val, _tl):
  {==}

# a reason further on stays a reason
def first_keeps(
  why: String,
  +rest: String,
  ev: {String.is_empty(rest) == False{} : Bool}
) -> {String.is_empty(S.first(why, rest)) == False{} : Bool}:
  match why:
    case SNil{}:
      ev
    case SCon{_h, _t}:
      {==}

# whatever the row's key is
def top_keeps(
  deps: Bool,
  tools: Bool,
  +val: E.Val,
  +rest: String,
  ev: {String.is_empty(rest) == False{} : Bool}
) -> {String.is_empty(S.top.at(deps, tools, val, rest)) == False{} : Bool}:
  match deps tools:
    case True{} _:
      first_keeps(S.table.why(False{}, "deps", "dependency", "deps", val), rest, ev)
    case False{} True{}:
      first_keeps(S.table.why(False{}, "tools", "tool", "tools", val), rest, ev)
    case False{} False{}:
      ev

def Laws.stray_found_later(before, after, ev):
  match before:
    case []:
      ev
    case hd <> +tl:
      match hd:
        case E.VPair{+name, +val}:
          top_keeps(String.eq(name, "deps"), String.eq(name, "tools"), val, S.strays(List.append(&2, E.Val, tl, after)),
            Laws.stray_found_later(tl, after, ev))
        case E.VStr{_t}:
          Laws.stray_found_later(tl, after, ev)
        case E.VSpan{_s, _n}:
          Laws.stray_found_later(tl, after, ev)
        case E.VInt{_s, _d}:
          Laws.stray_found_later(tl, after, ev)
        case E.VFlo{_s, _t}:
          Laws.stray_found_later(tl, after, ev)
        case E.VBool{_b}:
          Laws.stray_found_later(tl, after, ev)
        case E.VWhen{_w}:
          Laws.stray_found_later(tl, after, ev)
        case E.VArr{_i}:
          Laws.stray_found_later(tl, after, ev)
        case E.VInl{_r}:
          Laws.stray_found_later(tl, after, ev)
        case E.VHead{_p, _r}:
          Laws.stray_found_later(tl, after, ev)
        case E.VAot{_p, _r}:
          Laws.stray_found_later(tl, after, ev)
        case E.VAots{_p, _e}:
          Laws.stray_found_later(tl, after, ev)

# a reason for this key is the table's, and none leaves it to the rest's
def entry_sound(
  fine: Bool,
  +path: String,
  +name: String,
  +val: E.Val,
  +rest: String,
  +more: Bool,
  ih: {rest == "" : String} -> {more == True{} : Bool},
  ev: {S.entry.first(fine, path, name, val, rest) == "" : String}
) -> {Bool.and(fine, more) == True{} : Bool}:
  match fine:
    case True{}:
      ih(ev)
    case False{}:
      Eq.bit.absurd(&2, {Bool.and(False{}, more) == True{} : Bool},
        Equal.cong(String, Bool, ss => String.is_empty(ss), S.entry.why(path, name, val), "", ev))

def Laws.sound_entries_are_sections(path, rows, ev):
  match rows:
    case []:
      {==}
    case hd <> +tl:
      match hd:
        case E.VPair{+name, +val}:
          entry_sound(S.section(False{}, val), path, name, val, S.entries.why(False{}, path, tl), Laws.all.sections(tl),
            e0 => Laws.sound_entries_are_sections(path, tl, e0), ev)
        case E.VStr{_t}:
          Laws.sound_entries_are_sections(path, tl, ev)
        case E.VSpan{_s, _n}:
          Laws.sound_entries_are_sections(path, tl, ev)
        case E.VInt{_s, _d}:
          Laws.sound_entries_are_sections(path, tl, ev)
        case E.VFlo{_s, _t}:
          Laws.sound_entries_are_sections(path, tl, ev)
        case E.VBool{_b}:
          Laws.sound_entries_are_sections(path, tl, ev)
        case E.VWhen{_w}:
          Laws.sound_entries_are_sections(path, tl, ev)
        case E.VArr{_i}:
          Laws.sound_entries_are_sections(path, tl, ev)
        case E.VInl{_r}:
          Laws.sound_entries_are_sections(path, tl, ev)
        case E.VHead{_p, _r}:
          Laws.sound_entries_are_sections(path, tl, ev)
        case E.VAot{_p, _r}:
          Laws.sound_entries_are_sections(path, tl, ev)
        case E.VAots{_p, _e}:
          Laws.sound_entries_are_sections(path, tl, ev)

def Laws.entry_refused(path, name, val, tl, no):
  Equal.cong(Bool, String, bb => S.entry.first(bb, path, name, val, S.entries.why(False{}, path, tl)),
    S.section(False{}, val), False{}, no)

def Laws.entry_words(path, name, text, said):
  %Equal.sym(Bool, String.is_empty(text), False{}, said)
    : {"ez: [" ++ path ++ "] " ++ name ++ " is not a section; write a [" ++ path ++ "." ++ name ++
        "] section with hub = \"" ++ Bool.pick(String, _, name ++ "@<version>", text) ++ "\" under it"
      == "ez: [" ++ path ++ "] " ++ name ++ " is not a section; write a [" ++ path ++ "." ++ name ++
        "] section with hub = \"" ++ text ++ "\" under it" : String}
  {==}

def Laws.not_table_refused(_subject, _noun, _path, _text):
  {==}

# anything or true is true
def or_true(x: Bool) -> {Bool.or(x, True{}) == True{} : Bool}:
  match x:
    case True{}:
      {==}
    case False{}:
      {==}

# nothing dropped from a string is the string
def drop_none(text: String) -> {String.drop(text, 0n) == text : String}:
  match text:
    case SNil{}:
      {==}
    case SCon{_h, _t}:
      {==}

# a dep listed stays listed behind one more section
def dep_behind(
  hit: Bool,
  +sect: T.Sect,
  +rest: List<&2, M.Dep>,
  +name: String,
  +ev: {Laws.holds.dep(rest, name) == True{} : Bool}
) -> {Laws.holds.dep(M.deps.put(hit, sect, rest), name) == True{} : Bool}:
  match hit:
    case False{}:
      ev
    case True{}:
      match sect:
        case T.Sect{nn, ps}:
          +one = M.dep_of(nn, ps)
          %Equal.sym(Bool, Laws.holds.dep(rest, name), True{}, ev)
            : {Bool.or(String.eq(M.dep.name(one), name), _) == True{} : Bool}
          or_true(String.eq(M.dep.name(one), name))

# what follows a dep's sections is added to them
def dep_after(
  pre: List<&2, T.Sect>,
  +suf: List<&2, T.Sect>,
  +name: String,
  +ev: {Laws.holds.dep(M.deps(suf), name) == True{} : Bool}
) -> {Laws.holds.dep(M.deps(List.append(&2, T.Sect, pre, suf)), name) == True{} : Bool}:
  match pre:
    case []:
      ev
    case +hd <> +tl:
      dep_behind(String.starts_with(M.name_of(hd), "deps."), hd, M.deps(List.append(&2, T.Sect, tl, suf)),
        name, dep_after(tl, suf, name, ev))

# either this one or one further on
def dep_or(
  here: Bool,
  +rest: Bool,
  +more: Bool,
  ih: {rest == True{} : Bool} -> {more == True{} : Bool},
  ev: {Bool.or(here, rest) == True{} : Bool}
) -> {Bool.or(here, more) == True{} : Bool}:
  match here:
    case True{}:
      {==}
    case False{}:
      ih(ev)

# a dep listed by the first sections is listed by them and any after
def dep_front(
  hit: Bool,
  +sect: T.Sect,
  +rest: List<&2, M.Dep>,
  +more: List<&2, M.Dep>,
  +name: String,
  ih: {Laws.holds.dep(rest, name) == True{} : Bool} -> {Laws.holds.dep(more, name) == True{} : Bool},
  ev: {Laws.holds.dep(M.deps.put(hit, sect, rest), name) == True{} : Bool}
) -> {Laws.holds.dep(M.deps.put(hit, sect, more), name) == True{} : Bool}:
  match hit:
    case False{}:
      ih(ev)
    case True{}:
      match sect:
        case T.Sect{nn, ps}:
          dep_or(String.eq(M.dep.name(M.dep_of(nn, ps)), name),
            Laws.holds.dep(rest, name), Laws.holds.dep(more, name), ih, ev)

# what a dep's sections come before is added to them
def dep_before(
  pre: List<&2, T.Sect>,
  +suf: List<&2, T.Sect>,
  +name: String,
  ev: {Laws.holds.dep(M.deps(pre), name) == True{} : Bool}
) -> {Laws.holds.dep(M.deps(List.append(&2, T.Sect, pre, suf)), name) == True{} : Bool}:
  match pre:
    case []:
      Eq.bit.absurd(&2, {Laws.holds.dep(M.deps(suf), name) == True{} : Bool}, ev)
    case +hd <> +tl:
      dep_front(String.starts_with(M.name_of(hd), "deps."), hd, M.deps(tl),
        M.deps(List.append(&2, T.Sect, tl, suf)), name, e0 => dep_before(tl, suf, name, e0), ev)

# the rows before a dep's row add their sections before its own
def dep_past(
  before: List<&2, E.Val>,
  +rows: List<&2, E.Val>,
  +segs: List<&2, String>,
  +name: String,
  +ev: {Laws.holds.dep(M.deps(T.tables(rows, segs)), name) == True{} : Bool}
) -> {Laws.holds.dep(M.deps(T.tables(List.append(&2, E.Val, before, rows), segs)), name) == True{} : Bool}:
  match before:
    case []:
      ev
    case hd <> +tl:
      match hd:
        case E.VPair{+key, val}:
          match val:
            case E.VHead{_path, +sub}:
              +at : List<&2, String> = key <> segs
              dep_after(T.table.sects(at, sub, T.tables(sub, at)), T.tables(List.append(&2, E.Val, tl, rows), segs),
                name, dep_past(tl, rows, segs, name, ev))
            case E.VStr{_t}:
              dep_past(tl, rows, segs, name, ev)
            case E.VSpan{_s, _n}:
              dep_past(tl, rows, segs, name, ev)
            case E.VInt{_s, _d}:
              dep_past(tl, rows, segs, name, ev)
            case E.VFlo{_s, _t}:
              dep_past(tl, rows, segs, name, ev)
            case E.VBool{_b}:
              dep_past(tl, rows, segs, name, ev)
            case E.VWhen{_w}:
              dep_past(tl, rows, segs, name, ev)
            case E.VArr{_i}:
              dep_past(tl, rows, segs, name, ev)
            case E.VInl{_r}:
              dep_past(tl, rows, segs, name, ev)
            case E.VAot{_p, _r}:
              dep_past(tl, rows, segs, name, ev)
            case E.VAots{_p, _e}:
              dep_past(tl, rows, segs, name, ev)
            case E.VPair{_n, _v}:
              dep_past(tl, rows, segs, name, ev)
        case E.VStr{_t}:
          dep_past(tl, rows, segs, name, ev)
        case E.VSpan{_s, _n}:
          dep_past(tl, rows, segs, name, ev)
        case E.VInt{_s, _d}:
          dep_past(tl, rows, segs, name, ev)
        case E.VFlo{_s, _t}:
          dep_past(tl, rows, segs, name, ev)
        case E.VBool{_b}:
          dep_past(tl, rows, segs, name, ev)
        case E.VWhen{_w}:
          dep_past(tl, rows, segs, name, ev)
        case E.VArr{_i}:
          dep_past(tl, rows, segs, name, ev)
        case E.VInl{_r}:
          dep_past(tl, rows, segs, name, ev)
        case E.VHead{_p, _r}:
          dep_past(tl, rows, segs, name, ev)
        case E.VAot{_p, _r}:
          dep_past(tl, rows, segs, name, ev)
        case E.VAots{_p, _e}:
          dep_past(tl, rows, segs, name, ev)

# the dep's own section is listed, since it is no table of tables only
def dep_own(
  skip: Bool,
  +ps: List<&2, T.Kv>,
  +name: String,
  ev: {Bool.not(skip) == True{} : Bool}
) -> {Laws.holds.dep(M.deps(T.sect.put(skip, ps, [name, "deps"])), T.key(name)) == True{} : Bool}:
  match skip:
    case True{}:
      Eq.bit.absurd(&2, {Laws.holds.dep(M.deps(T.sect.put(True{}, ps, [name, "deps"])), T.key(name)) == True{}
        : Bool}, ev)
    case False{}:
      +key = T.key(name)
      %Equal.sym(String, String.drop(key, 0n), key, drop_none(key))
        : {Bool.or(String.eq(_, key), False{}) == True{} : Bool}
      %Equal.sym(Bool, String.eq(key, key), True{}, Eq.string_eq_self(key))
        : {Bool.or(_, False{}) == True{} : Bool}
      {==}

def Laws.dep_is_held(before, name, path, sub, after, top, tl, ev):
  +inner = List.append(&2, E.Val, before, E.VPair{name, E.VHead{path, sub}} <> after)
  +segs : List<&2, String> = ["deps"]
  +at : List<&2, String> = [name, "deps"]
  +own = T.table.sects(at, sub, T.tables(sub, at))
  +here = dep_before(T.sect.keep(T.pairs.of(sub), T.has.table(sub), at), T.tables(sub, at), T.key(name),
    dep_own(S.parent(sub), T.pairs.of(sub), name, ev))
  +row = dep_before(own, T.tables(after, segs), T.key(name), here)
  +all = dep_past(before, E.VPair{name, E.VHead{path, sub}} <> after, segs, T.key(name), row)
  +table = dep_after(T.sect.keep(T.pairs.of(inner), T.has.table(inner), segs), T.tables(inner, segs), T.key(name),
    all)
  dep_before(T.table.sects(segs, inner, T.tables(inner, segs)), T.tables(tl, []), T.key(name), table)

# a tool listed stays listed behind one more section
def tool_behind(
  hit: Bool,
  +sect: T.Sect,
  +rest: List<&2, M.Cli>,
  +name: String,
  +ev: {Laws.holds.tool(rest, name) == True{} : Bool}
) -> {Laws.holds.tool(M.tools.put(hit, sect, rest), name) == True{} : Bool}:
  match hit:
    case False{}:
      ev
    case True{}:
      match sect:
        case T.Sect{nn, ps}:
          +one = M.tool_of(nn, ps)
          %Equal.sym(Bool, Laws.holds.tool(rest, name), True{}, ev)
            : {Bool.or(String.eq(M.tool.name(one), name), _) == True{} : Bool}
          or_true(String.eq(M.tool.name(one), name))

# what follows a tool's sections is added to them
def tool_after(
  pre: List<&2, T.Sect>,
  +suf: List<&2, T.Sect>,
  +name: String,
  +ev: {Laws.holds.tool(M.tools(suf), name) == True{} : Bool}
) -> {Laws.holds.tool(M.tools(List.append(&2, T.Sect, pre, suf)), name) == True{} : Bool}:
  match pre:
    case []:
      ev
    case +hd <> +tl:
      tool_behind(String.starts_with(M.name_of(hd), "tools."), hd, M.tools(List.append(&2, T.Sect, tl, suf)),
        name, tool_after(tl, suf, name, ev))

# either this one or one further on
def tool_or(
  here: Bool,
  +rest: Bool,
  +more: Bool,
  ih: {rest == True{} : Bool} -> {more == True{} : Bool},
  ev: {Bool.or(here, rest) == True{} : Bool}
) -> {Bool.or(here, more) == True{} : Bool}:
  match here:
    case True{}:
      {==}
    case False{}:
      ih(ev)

# a tool listed by the first sections is listed by them and any after
def tool_front(
  hit: Bool,
  +sect: T.Sect,
  +rest: List<&2, M.Cli>,
  +more: List<&2, M.Cli>,
  +name: String,
  ih: {Laws.holds.tool(rest, name) == True{} : Bool} -> {Laws.holds.tool(more, name) == True{} : Bool},
  ev: {Laws.holds.tool(M.tools.put(hit, sect, rest), name) == True{} : Bool}
) -> {Laws.holds.tool(M.tools.put(hit, sect, more), name) == True{} : Bool}:
  match hit:
    case False{}:
      ih(ev)
    case True{}:
      match sect:
        case T.Sect{nn, ps}:
          tool_or(String.eq(M.tool.name(M.tool_of(nn, ps)), name),
            Laws.holds.tool(rest, name), Laws.holds.tool(more, name), ih, ev)

# what a tool's sections come before is added to them
def tool_before(
  pre: List<&2, T.Sect>,
  +suf: List<&2, T.Sect>,
  +name: String,
  ev: {Laws.holds.tool(M.tools(pre), name) == True{} : Bool}
) -> {Laws.holds.tool(M.tools(List.append(&2, T.Sect, pre, suf)), name) == True{} : Bool}:
  match pre:
    case []:
      Eq.bit.absurd(&2, {Laws.holds.tool(M.tools(suf), name) == True{} : Bool}, ev)
    case +hd <> +tl:
      tool_front(String.starts_with(M.name_of(hd), "tools."), hd, M.tools(tl),
        M.tools(List.append(&2, T.Sect, tl, suf)), name, e0 => tool_before(tl, suf, name, e0), ev)

# the rows before a tool's row add their sections before its own
def tool_past(
  before: List<&2, E.Val>,
  +rows: List<&2, E.Val>,
  +segs: List<&2, String>,
  +name: String,
  +ev: {Laws.holds.tool(M.tools(T.tables(rows, segs)), name) == True{} : Bool}
) -> {Laws.holds.tool(M.tools(T.tables(List.append(&2, E.Val, before, rows), segs)), name) == True{} : Bool}:
  match before:
    case []:
      ev
    case hd <> +tl:
      match hd:
        case E.VPair{+key, val}:
          match val:
            case E.VHead{_path, +sub}:
              +at : List<&2, String> = key <> segs
              tool_after(T.table.sects(at, sub, T.tables(sub, at)), T.tables(List.append(&2, E.Val, tl, rows), segs),
                name, tool_past(tl, rows, segs, name, ev))
            case E.VStr{_t}:
              tool_past(tl, rows, segs, name, ev)
            case E.VSpan{_s, _n}:
              tool_past(tl, rows, segs, name, ev)
            case E.VInt{_s, _d}:
              tool_past(tl, rows, segs, name, ev)
            case E.VFlo{_s, _t}:
              tool_past(tl, rows, segs, name, ev)
            case E.VBool{_b}:
              tool_past(tl, rows, segs, name, ev)
            case E.VWhen{_w}:
              tool_past(tl, rows, segs, name, ev)
            case E.VArr{_i}:
              tool_past(tl, rows, segs, name, ev)
            case E.VInl{_r}:
              tool_past(tl, rows, segs, name, ev)
            case E.VAot{_p, _r}:
              tool_past(tl, rows, segs, name, ev)
            case E.VAots{_p, _e}:
              tool_past(tl, rows, segs, name, ev)
            case E.VPair{_n, _v}:
              tool_past(tl, rows, segs, name, ev)
        case E.VStr{_t}:
          tool_past(tl, rows, segs, name, ev)
        case E.VSpan{_s, _n}:
          tool_past(tl, rows, segs, name, ev)
        case E.VInt{_s, _d}:
          tool_past(tl, rows, segs, name, ev)
        case E.VFlo{_s, _t}:
          tool_past(tl, rows, segs, name, ev)
        case E.VBool{_b}:
          tool_past(tl, rows, segs, name, ev)
        case E.VWhen{_w}:
          tool_past(tl, rows, segs, name, ev)
        case E.VArr{_i}:
          tool_past(tl, rows, segs, name, ev)
        case E.VInl{_r}:
          tool_past(tl, rows, segs, name, ev)
        case E.VHead{_p, _r}:
          tool_past(tl, rows, segs, name, ev)
        case E.VAot{_p, _r}:
          tool_past(tl, rows, segs, name, ev)
        case E.VAots{_p, _e}:
          tool_past(tl, rows, segs, name, ev)

# the tool's own section is listed, since it is no table of tables only
def tool_own(
  skip: Bool,
  +ps: List<&2, T.Kv>,
  +name: String,
  ev: {Bool.not(skip) == True{} : Bool}
) -> {Laws.holds.tool(M.tools(T.sect.put(skip, ps, [name, "tools"])), T.key(name)) == True{} : Bool}:
  match skip:
    case True{}:
      Eq.bit.absurd(&2, {Laws.holds.tool(M.tools(T.sect.put(True{}, ps, [name, "tools"])), T.key(name)) == True{}
        : Bool}, ev)
    case False{}:
      +key = T.key(name)
      %Equal.sym(String, String.drop(key, 0n), key, drop_none(key))
        : {Bool.or(String.eq(_, key), False{}) == True{} : Bool}
      %Equal.sym(Bool, String.eq(key, key), True{}, Eq.string_eq_self(key))
        : {Bool.or(_, False{}) == True{} : Bool}
      {==}

def Laws.tool_is_held(before, name, path, sub, after, top, tl, ev):
  +inner = List.append(&2, E.Val, before, E.VPair{name, E.VHead{path, sub}} <> after)
  +segs : List<&2, String> = ["tools"]
  +at : List<&2, String> = [name, "tools"]
  +own = T.table.sects(at, sub, T.tables(sub, at))
  +here = tool_before(T.sect.keep(T.pairs.of(sub), T.has.table(sub), at), T.tables(sub, at), T.key(name),
    tool_own(S.parent(sub), T.pairs.of(sub), name, ev))
  +row = tool_before(own, T.tables(after, segs), T.key(name), here)
  +all = tool_past(before, E.VPair{name, E.VHead{path, sub}} <> after, segs, T.key(name), row)
  +table = tool_after(T.sect.keep(T.pairs.of(inner), T.has.table(inner), segs), T.tables(inner, segs), T.key(name),
    all)
  tool_before(T.table.sects(segs, inner, T.tables(inner, segs)), T.tables(tl, []), T.key(name), table)

def Laws.said_syntax(why, no):
  %Equal.sym(Bool, String.starts_with(why, "ez: "), False{}, no)
    : {"ez: " ++ Bool.pick(String, _, M.bare(why), "error: " ++ why) == "ez: error: " ++ why : String}
  {==}

def Laws.said_entry(why):
  Equal.cong(String, String, ss => "ez: " ++ ss, String.drop(why, 0n), why, drop_none(why))
