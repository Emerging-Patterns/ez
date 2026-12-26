# proofs of laws/NarNodeIsItsParts.bend
import Base
import ../src/check/eq.bend as Eq
import ../src/pkg/pkg.bend as K
import ../src/share/sha.bend as Sha
import ../src/sha/nar.bend as Nar
import ../laws/NarNodeIsItsParts.bend as Laws

# LAW: a string written onto a text is the string and then the text
law str_onto:
  for +text: String
  for +rest: String
  {Nar.str.onto(text, rest) == String.append(Nar.str(text), rest) : String}

def str_onto(text, rest):
  +n = String.length(text)
  +pad = Nar.zeros(Nar.pad.of(n))
  %Equal.sym(String, String.append(Nar.str(text), rest),
      String.append(Nar.le64(n), String.append(String.append(text, pad), rest)),
      Eq.append_assoc(Nar.le64(n), String.append(text, pad), rest))
    : {Nar.str.onto(text, rest) == _ : String}
  %Equal.sym(String, String.append(String.append(text, pad), rest), String.append(text, String.append(pad, rest)),
      Eq.append_assoc(text, pad, rest))
    : {Nar.str.onto(text, rest) == String.append(Nar.le64(n), _) : String}
  {==}

def Laws.nar_regular_parts(ex, contents):
  %str_onto(Sha.utf8(contents), Nar.str(")"))
    : {Nar.regular(ex, contents) == Nar.str("(") ++ Nar.str("type") ++ Nar.str("regular") ++ Nar.exec.fields(ex)
      ++ Nar.str("contents") ++ _ : String}
  {==}

# LAW: an entry written onto a text is its parts and then the text
law entry_onto:
  for item: K.Item
  for +rest: String
  {Nar.entry.onto(item, rest) == String.append(Laws.entry(item), rest) : String}

def entry_onto(item, rest):
  match item:
    case K.Item{+name, +node}:
      +text = Sha.utf8(name)
      +more = Nar.str("node") ++ node ++ Nar.str(")")
      +head = Nar.str("entry") ++ Nar.str("(") ++ Nar.str("name")
      %Equal.sym(String, String.append(String.append(Nar.str(text), more), rest),
          String.append(Nar.str(text), String.append(more, rest)), Eq.append_assoc(Nar.str(text), more, rest))
        : {Nar.entry.onto(K.Item{name, node}, rest) == String.append(head, _) : String}
      %Equal.sym(String, String.append(String.append(node, Nar.str(")")), rest),
          String.append(node, String.append(Nar.str(")"), rest)), Eq.append_assoc(node, Nar.str(")"), rest))
        : {Nar.entry.onto(K.Item{name, node}, rest)
          == String.append(head, String.append(Nar.str(text), String.append(Nar.str("node"), _))) : String}
      %str_onto(text, String.append(Nar.str("node"), String.append(node, String.append(Nar.str(")"), rest))))
        : {Nar.entry.onto(K.Item{name, node}, rest) == String.append(head, _) : String}
      {==}

# LAW: so are the entries of a directory
law entries_onto:
  for es: List<&2, K.Item>
  for +rest: String
  {Nar.entries.onto(es, rest) == String.append(Laws.entries(es), rest) : String}

def entries_onto(es, rest):
  match es:
    case []:
      {==}
    case +hd <> +tl:
      %Equal.sym(String, String.append(String.append(Laws.entry(hd), Laws.entries(tl)), rest),
          String.append(Laws.entry(hd), String.append(Laws.entries(tl), rest)),
          Eq.append_assoc(Laws.entry(hd), Laws.entries(tl), rest))
        : {Nar.entries.onto(hd <> tl, rest) == _ : String}
      %entries_onto(tl, rest)
        : {Nar.entries.onto(hd <> tl, rest) == String.append(Laws.entry(hd), _) : String}
      entry_onto(hd, Nar.entries.onto(tl, rest))

def Laws.nar_directory_parts(es):
  %entries_onto(es, Nar.str(")"))
    : {Nar.directory(es) == Nar.str("(") ++ Nar.str("type") ++ Nar.str("directory") ++ _ : String}
  {==}
