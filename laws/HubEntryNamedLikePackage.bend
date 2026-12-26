# The entry of a hub package nobody chose a file of. The hub does not say
# which file a package is meant to be imported by, so ez goes by what
# packages do: it is `main.bend` when the package holds one; else the file
# named like the package, tried whole and then without each leading word, so
# `bend-kit-bytes` is imported by `bend-kit-bytes.bend`, else
# `kit-bytes.bend`, else `bytes.bend`; else its first top-level `.bend` file
# in manifest order that is not `LAWS.bend` or `PROOF.bend`, which state and
# prove a package and are not what it is used for; else the first of any. It
# is always a file the package holds, or none.
import Base
import ../src/pkg/pkg.bend as K
import ../src/pkg/entry.bend as Ent
import ../src/check/str.bend as Str

# LAW: a package that holds `main.bend` is imported by it
law entry_main:
  for part: String
  for +fs: List<&2, K.Item>
  for e: {True{} == Ent.holds(fs, "main.bend") : Bool}
  {Ent.of(part, fs) == "main.bend" : String}

# LAW: one that does not, and holds a file its name names, is imported by the
# first such file
law entry_named:
  for +part: String
  for +fs: List<&2, K.Item>
  for e: {False{} == Ent.holds(fs, "main.bend") : Bool}
  for some: {False{} == String.is_empty(Ent.first.held(Ent.names(part), fs)) : Bool}
  {Ent.of(part, fs) == Ent.first.held(Ent.names(part), fs) : String}

# LAW: a name with a dash in it names its whole self first, then what the
# rest of it names
law names_dashed:
  for +word: String
  for +rest: String
  for +one: {Str.clear(word, '-') == True{} : Bool}
  {Ent.names(String.append(word, SCon{'-', rest}))
    == String.append(String.append(word, SCon{'-', rest}), ".bend") <> Ent.names(rest)
    : List<&2, String>}

# LAW: a name with no dash names itself alone
law names_plain:
  for +word: String
  for +one: {Str.clear(word, '-') == True{} : Bool}
  {Ent.names(word) == [String.append(word, ".bend")] : List<&2, String>}

# LAW: of the files a name names, the first the package holds is taken
law named_taken:
  for +c: String
  for +t: List<&2, String>
  for +fs: List<&2, K.Item>
  for e: {True{} == Ent.holds(fs, c) : Bool}
  {Ent.first.held(c <> t, fs) == c : String}

# LAW: and one it does not hold is passed over
law named_passed:
  for +c: String
  for +t: List<&2, String>
  for +fs: List<&2, K.Item>
  for e: {False{} == Ent.holds(fs, c) : Bool}
  {Ent.first.held(c <> t, fs) == Ent.first.held(t, fs) : String}

# LAW: with no `main.bend` and no file its name names, a package that holds a
# top-level `.bend` file other than `LAWS.bend` and `PROOF.bend` is imported
# by such a file
law entry_not_gate:
  for +part: String
  for +fs: List<&2, K.Item>
  for +at: String
  for main: {False{} == Ent.holds(fs, "main.bend") : Bool}
  for named: {True{} == String.is_empty(Ent.first.held(Ent.names(part), fs)) : Bool}
  for +held: {Ent.holds(fs, at) == True{} : Bool}
  for +code: {Ent.fits(True{}, at) == True{} : Bool}
  {Ent.fits(True{}, Ent.of(part, fs)) == True{} : Bool}

# LAW: the entry is a file the package holds, or none
law entry_held:
  for +part: String
  for +fs: List<&2, K.Item>
  for +some: {String.is_empty(Ent.of(part, fs)) == False{} : Bool}
  {Ent.holds(fs, Ent.of(part, fs)) == True{} : Bool}
