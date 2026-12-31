# A table that lists by name, `[deps]`, `[tools]` or `[workspace.deps]`, holds
# sections and nothing else. `ezjson = "ezjson@1.14.0.0"` under `[deps]`, an
# inline table there, a table that only holds tables, and a `deps` or `tools`
# that is no table, were read as nothing, so the next write lost them without a
# word. A ledger that has one is refused, naming the key and the section to
# write, and a command whose ledger is refused writes nothing
# (laws/UnreadLedgerNeverWritten.bend).
import Base
import emerging-eztoml@0.11.0.0/main.bend as E
import ../src/toml/toml.bend as T
import ../src/ledger/manifest.bend as M
import ../src/ledger/sections.bend as S

# whether every key among a table's rows holds a section. Law vocabulary: ez
# never calls these.
def all.sections(rows: List<&2, E.Val>) -> Bool:
  match rows:
    case []:
      True{}
    case E.VPair{_name, val} <> tl:
      rest = all.sections(tl)
      Bool.and(S.section(False{}, val), rest)
    case _hd <> tl:
      all.sections(tl)

# whether a dependency of this name is listed
def holds.dep(ds: List<&2, M.Dep>, +name: String) -> Bool:
  match ds:
    case []:
      False{}
    case hd <> tl:
      rest = holds.dep(tl, name)
      Bool.or(String.eq(M.dep.name(hd), name), rest)

# whether a tool of this name is listed
def holds.tool(ts: List<&2, M.Cli>, +name: String) -> Bool:
  match ts:
    case []:
      False{}
    case hd <> tl:
      rest = holds.tool(tl, name)
      Bool.or(String.eq(M.tool.name(hd), name), rest)

# LAW: a ledger that is read holds no key that would be lost
law read_holds_no_stray:
  for +text: String
  for +mm: M.Manifest
  for ev: {M.parse(text) == M.Good{mm} : M.Read}
  {S.strays(E.root(E.parse(text))) == "" : String}

# LAW: and a document that would lose one is refused with the reason
law stray_refused:
  for +text: String
  for +ch: Char
  for +more: String
  for es: {E.bad(E.parse(text)) == "" : String}
  for ev: {S.strays(E.root(E.parse(text))) == SCon{ch, more} : String}
  {M.parse(text) == M.Bad{SCon{ch, more}} : M.Read}

# LAW: what `deps` holds is judged
law deps_key_judged:
  for val: E.Val
  for tl: List<&2, E.Val>
  {S.strays(E.VPair{"deps", val} <> tl)
    == S.first(S.table.why(False{}, "deps", "dependency", "deps", val), S.strays(tl)) : String}

# LAW: and so is what `tools` holds
law tools_key_judged:
  for val: E.Val
  for tl: List<&2, E.Val>
  {S.strays(E.VPair{"tools", val} <> tl)
    == S.first(S.table.why(False{}, "tools", "tool", "tools", val), S.strays(tl)) : String}

# LAW: a reason is found whatever rows stand before it
law stray_found_later:
  for +before: List<&2, E.Val>
  for +after: List<&2, E.Val>
  for +ev: {String.is_empty(S.strays(after)) == False{} : Bool}
  {String.is_empty(S.strays(List.append(&2, E.Val, before, after))) == False{} : Bool}

# LAW: a table with no reason against it holds only sections
law sound_entries_are_sections:
  for +path: String
  for +rows: List<&2, E.Val>
  for +ev: {S.entries.why(False{}, path, rows) == "" : String}
  {all.sections(rows) == True{} : Bool}

# LAW: a key that holds no section is refused, naming it and the section to
# write
law entry_refused:
  for +path: String
  for +name: String
  for +val: E.Val
  for tl: List<&2, E.Val>
  for no: {S.section(False{}, val) == False{} : Bool}
  {S.entries.why(False{}, path, E.VPair{name, val} <> tl) == S.entry.why(path, name, val) : String}

# LAW: in the words `[workspace.deps]` is refused in
law entry_words:
  for +path: String
  for +name: String
  for +text: String
  for said: {String.is_empty(text) == False{} : Bool}
  {S.entry.why(path, name, E.VStr{text})
    == "ez: [" ++ path ++ "] " ++ name ++ " is not a section; write a [" ++ path ++ "." ++ name ++
      "] section with hub = \"" ++ text ++ "\" under it" : String}

# LAW: a `deps` or `tools` that is no table is refused too
law not_table_refused:
  for +subject: String
  for +noun: String
  for +path: String
  for +text: String
  {S.table.why(False{}, subject, noun, path, E.VStr{text})
    == "ez: " ++ subject ++ " is not a table; write each " ++ noun ++ " as a [" ++ path ++ ".<name>] section"
    : String}

# LAW: every section under `deps` is a dependency of what is read, wherever it
# stands among the others
law dep_is_held:
  for +before: List<&2, E.Val>
  for +name: String
  for +path: String
  for +sub: List<&2, E.Val>
  for +after: List<&2, E.Val>
  for +top: String
  for +tl: List<&2, E.Val>
  for +ev: {S.section(False{}, E.VHead{path, sub}) == True{} : Bool}
  {holds.dep(M.deps(T.tables(E.VPair{"deps",
      E.VHead{top, List.append(&2, E.Val, before, E.VPair{name, E.VHead{path, sub}} <> after)}} <> tl, [])),
    T.key(name)) == True{} : Bool}

# LAW: and every section under `tools` is a tool
law tool_is_held:
  for +before: List<&2, E.Val>
  for +name: String
  for +path: String
  for +sub: List<&2, E.Val>
  for +after: List<&2, E.Val>
  for +top: String
  for +tl: List<&2, E.Val>
  for +ev: {S.section(False{}, E.VHead{path, sub}) == True{} : Bool}
  {holds.tool(M.tools(T.tables(E.VPair{"tools",
      E.VHead{top, List.append(&2, E.Val, before, E.VPair{name, E.VHead{path, sub}} <> after)}} <> tl, [])),
    T.key(name)) == True{} : Bool}

# LAW: a refusal of a syntax error is marked as one
law said_syntax:
  for +why: String
  for no: {String.starts_with(why, "ez: ") == False{} : Bool}
  {M.said(why) == "ez: error: " ++ why : String}

# LAW: and a refusal of an entry that would be lost is said as it is written,
# once
law said_entry:
  for +why: String
  {M.said("ez: " ++ why) == "ez: " ++ why : String}
