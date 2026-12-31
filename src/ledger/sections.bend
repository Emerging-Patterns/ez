# ledger/sections: a table that lists by name, `[deps]`, `[tools]` or
# `[workspace.deps]`, holds sections and nothing else. A key there with a
# value of its own is read by nothing and written back by nothing, so a
# ledger that has one is refused, with the key and the section to write
# (laws/LedgerKeepsEveryEntry.bend).
import Base
import emerging-eztoml@0.11.0.0/main.bend as E
import ../toml/toml.bend as T

# whether a table holds nothing of its own, only tables
def parent(+rows: List<&2, E.Val>) -> Bool:
  Bool.and(List.is_empty(&2, T.Kv, T.pairs.of(rows)), T.has.table(rows))

# whether a value is a section. `nests` allows a table that only holds tables,
# which reads as no section of its own.
def section(nests: Bool, val: E.Val) -> Bool:
  match val:
    case E.VHead{_path, +rows}:
      Bool.or(nests, Bool.not(parent(rows)))
    case _:
      False{}

# the hub package an inline table or a bare value names, "" for none
def inline.hub(val: E.Val) -> String:
  match val:
    case E.VInl{rows}:
      T.value(T.pairs.of(rows), "hub")
    case _:
      T.value(T.pair.of("hub", val), "hub")

# a `<name>@<version>`, or the form of one when none was written
def hub.or(+hub: String, +name: String) -> String:
  Bool.pick(String, String.is_empty(hub), name ++ "@<version>", hub)

# why a key that holds no section is refused, naming it and what to write
def entry.why(+path: String, +name: String, val: E.Val) -> String:
  "ez: [" ++ path ++ "] " ++ name ++ " is not a section; write a [" ++ path ++ "." ++ name ++
    "] section with hub = \"" ++ hub.or(inline.hub(val), name) ++ "\" under it"

# why this key is refused, or the reason further on when it holds a section
def entry.first(fine: Bool, +path: String, +name: String, val: E.Val, rest: String) -> String:
  match fine:
    case True{}:
      rest
    case False{}:
      entry.why(path, name, val)

# why the first of these keys that holds no section is refused, "" when each
# holds one
def entries.why(+nests: Bool, +path: String, rows: List<&2, E.Val>) -> String:
  match rows:
    case []:
      ""
    case E.VPair{+name, +val} <> tl:
      entry.first(section(nests, val), path, name, val, entries.why(nests, path, tl))
    case _hd <> tl:
      entries.why(nests, path, tl)

# why what such a table's key holds cannot be read, "" when it can. `subject`
# names the key, `noun` what it lists, and `path` the sections to write.
def table.why(+nests: Bool, +subject: String, +noun: String, +path: String, val: E.Val) -> String:
  match val:
    case E.VHead{_path, rows}:
      entries.why(nests, path, rows)
    case _:
      "ez: " ++ subject ++ " is not a table; write each " ++ noun ++ " as a [" ++ path ++ ".<name>] section"

# the first of two reasons
def first(+why: String, rest: String) -> String:
  Bool.pick(String, String.is_empty(why), rest, why)

# why this top-level key is refused, when it is `deps` or `tools`, otherwise
# the reason further on
def top.at(deps: Bool, tools: Bool, val: E.Val, rest: String) -> String:
  match deps tools:
    case True{} _:
      first(table.why(False{}, "deps", "dependency", "deps", val), rest)
    case False{} True{}:
      first(table.why(False{}, "tools", "tool", "tools", val), rest)
    case False{} False{}:
      rest

# why a ledger's rows hold a dependency or a tool that would be lost, "" when
# they hold none
def strays(rows: List<&2, E.Val>) -> String:
  match rows:
    case []:
      ""
    case E.VPair{+name, val} <> tl:
      top.at(String.eq(name, "deps"), String.eq(name, "tools"), val, strays(tl))
    case _hd <> tl:
      strays(tl)
