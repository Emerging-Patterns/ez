# nothing in a shared table is passed over: each entry is read, judged, filled
# with its pin, moved by an upgrade and written, in its place, and the others
# with it. A key under `deps` that holds no section, and a name ez.toml cannot
# write as a section header, are refused.
import Base
import ../src/ledger/manifest.bend as M
import ../src/ws/shared.bend as Sh
import ../src/ws/workspace.bend as W
import ../src/toml/toml.bend as T
import emerging-eztoml@0.11.0.0/main.bend as E
import ../src/ws/up.bend as UUp

# LAW: a name is shared when the first entry has it or one of the rest does
law had_first_or_rest:
  for +d: M.Dep
  for +tl: List<&2, M.Dep>
  for +name: String
  {Sh.has(d <> tl, name) == Bool.or(String.eq(M.dep.name(d), name), Sh.has(tl, name)) : Bool}

# LAW: every entry gets the pin recorded under its name, in its place
law every_entry_filled:
  for +d: M.Dep
  for +tl: List<&2, M.Dep>
  for +recs: List<&2, M.Dep>
  {Sh.fill.all(d <> tl, recs) == Sh.fill.one(d, recs) <> Sh.fill.all(tl, recs) : List<&2, M.Dep>}

# LAW: the reason the table cannot be shared is the first entry's, or else the rest's
law every_entry_judged:
  for +d: M.Dep
  for +tl: List<&2, M.Dep>
  {Sh.bad(d <> tl) == Sh.first(Sh.bad.src(d), Sh.bad(tl)) : String}

# LAW: every entry is written, in its place
law every_entry_written:
  for +d: M.Dep
  for +tl: List<&2, M.Dep>
  {Sh.text.all(d <> tl) == String.append(Sh.text.one(d), Sh.text.all(tl)) : String}

# LAW: every section under `deps` is read as an entry, in its place
law every_section_read:
  for +name: String
  for +path: String
  for +rows: List<&2, E.Val>
  for +tl: List<&2, E.Val>
  {W.shared.all(E.VPair{name, E.VHead{path, rows}} <> tl)
    == M.dep_of(String.append("deps.", name), T.pairs.of(rows)) <> W.shared.all(tl) : List<&2, M.Dep>}

# LAW: the `deps` key of `[workspace]` is where the entries are read from
law deps_table_read:
  for +val: E.Val
  for +tl: List<&2, E.Val>
  {W.shared.rows(E.VPair{"deps", val} <> tl) == W.shared.val(val) : List<&2, M.Dep>}

# LAW: and a key that is not `deps` is passed over
law other_key_passed:
  for +name: String
  for +val: E.Val
  for +tl: List<&2, E.Val>
  for +no: {String.eq(name, "deps") == False{} : Bool}
  {W.shared.rows(E.VPair{name, val} <> tl) == W.shared.rows(tl) : List<&2, M.Dep>}

# LAW: a key under `deps` that holds no section is refused, naming it, and the
# section to write with the hub package the value said
law value_entry_refused:
  for +name: String
  for +text: String
  for +tl: List<&2, E.Val>
  for +said: {String.is_empty(text) == False{} : Bool}
  {W.shared.all.why(E.VPair{name, E.VStr{text}} <> tl)
    == String.append("ez: [workspace.deps] ", String.append(name, String.append(
      " is not a section; write a [workspace.deps.", String.append(name, String.append(
        "] section with hub = \"", String.append(text, "\" under it")))))) : String}

# LAW: and a `deps` that is no table is refused too, saying what to write
law deps_not_table_refused:
  for +text: String
  {W.shared.val.why(E.VStr{text})
    == "ez: [workspace] deps is not a table; write each shared dependency as a [workspace.deps.<name>] section"
    : String}

# LAW: a key that holds a section leaves the reason to the rest
law section_entry_passed:
  for +name: String
  for +path: String
  for +rows: List<&2, E.Val>
  for +tl: List<&2, E.Val>
  {W.shared.all.why(E.VPair{name, E.VHead{path, rows}} <> tl) == W.shared.all.why(tl) : String}

# LAW: what `deps` holds is judged
law deps_judged:
  for +val: E.Val
  for +tl: List<&2, E.Val>
  {W.shared.why(E.VPair{"deps", val} <> tl) == W.shared.val.why(val) : String}

# LAW: and a key that is not `deps` is not
law other_key_not_judged:
  for +name: String
  for +val: E.Val
  for +tl: List<&2, E.Val>
  for +no: {String.eq(name, "deps") == False{} : Bool}
  {W.shared.why(E.VPair{name, val} <> tl) == W.shared.why(tl) : String}

# LAW: a `[workspace]` whose shared table cannot be read is no workspace that can be read, whatever its members say
law unreadable_table_refused:
  for +rows: List<&2, E.Val>
  for +no: {String.is_empty(W.shared.why(rows)) == False{} : Bool}
  {W.table(rows) == W.Bad{W.shared.why(rows)} : W.Read}

# LAW: an entry whose name ez.toml cannot write as a section header is refused with the others that cannot be shared
law entry_name_refused:
  for +name: String
  for +src: M.Source
  for +hash: String
  for +entry: String
  {Sh.bad.name(False{}, name, src, hash, entry)
    == String.append("ez: [workspace.deps] in ez.toml shares \"", String.append(name, "\"; a shared name is letters, digits, - and _")) : String}

# LAW: and whether it can is asked of its name
law entry_name_asked:
  for +name: String
  for +hash: String
  for +file: String
  for +src: M.Source
  {Sh.bad.src(M.Dep{name, hash, file, src}) == Sh.bad.name(E.bare(name), name, src, hash, file) : String}

# LAW: an upgrade takes every entry, in its place
law every_entry_moved:
  for +d: M.Dep
  for +tl: List<&2, M.Dep>
  for +recs: List<&2, M.Dep>
  for +js: List<&2, M.Dep>
  {UUp.shared.moved.all(d <> tl, recs, js)
    == UUp.shared.moved.one(d, recs, js) <> UUp.shared.moved.all(tl, recs, js) : List<&2, M.Dep>}

# LAW: an entry the joint ledger has takes its pin there, and the rest of the table follows
law entry_takes_pin:
  for +d: M.Dep
  for +tl: List<&2, M.Dep>
  for +recs: List<&2, M.Dep>
  for +js: List<&2, M.Dep>
  for +held: {Sh.has(js, M.dep.name(Sh.fill.one(d, recs))) == True{} : Bool}
  {UUp.shared.moved.all(d <> tl, recs, js)
    == UUp.shared.ask(d, Sh.fill.one(d, recs), UUp.dep.back(Sh.fill.one(d, recs), js))
      <> UUp.shared.moved.all(tl, recs, js) : List<&2, M.Dep>}

# LAW: and one it has not keeps its pin, the rest of the table following
law entry_keeps_pin:
  for +d: M.Dep
  for +tl: List<&2, M.Dep>
  for +recs: List<&2, M.Dep>
  for +js: List<&2, M.Dep>
  for +miss: {Sh.has(js, M.dep.name(Sh.fill.one(d, recs))) == False{} : Bool}
  {UUp.shared.moved.all(d <> tl, recs, js)
    == UUp.shared.ask(d, Sh.fill.one(d, recs), Sh.fill.one(d, recs)) <> UUp.shared.moved.all(tl, recs, js)
    : List<&2, M.Dep>}
