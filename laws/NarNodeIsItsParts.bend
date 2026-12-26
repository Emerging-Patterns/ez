# A node of a NAR is its parts, in the order nix's dumper writes them, each a
# NAR string: a regular file's node is `(`, `type`, `regular`, the two fields
# that mark it executable when it is, `contents`, its bytes and `)`; a
# directory's is `(`, `type`, `directory`, its entries in the order given and
# `)`; and an entry is `entry`, `(`, `name`, its name, `node`, its node and
# `)`. It holds for every text, name and list of entries. That nix's dumper
# writes these parts is trusted in src/sha/nar.bend.
#
# This is internal behavior, not interface: it holds src/sha/nar.bend's writer
# in place. The writer puts each node in front of what follows it, so that a
# file's bytes are not copied again for every part beside them, and a byte out
# of place would give every checkout a hash nix does not agree with.
# also rests on: laws/NarHashForm.bend
import Base
import ../src/pkg/pkg.bend as K
import ../src/share/sha.bend as Sha
import ../src/sha/nar.bend as Nar

# one entry's parts
def entry(item: K.Item) -> String:
  K.Item{name, node} = item
  Nar.str("entry") ++ Nar.str("(") ++ Nar.str("name") ++ Nar.str(Sha.utf8(name)) ++ Nar.str("node") ++ node
    ++ Nar.str(")")

# every entry's parts, in the order given
def entries(es: List<&2, K.Item>) -> String:
  match es:
    case []:
      ""
    case hd <> tl:
      entry(hd) ++ entries(tl)

# LAW: a regular file's node is its parts
law nar_regular_parts:
  for +ex: Bool
  for +contents: String
  {Nar.regular(ex, contents) == Nar.str("(") ++ Nar.str("type") ++ Nar.str("regular") ++ Nar.exec.fields(ex)
    ++ Nar.str("contents") ++ Nar.str(Sha.utf8(contents)) ++ Nar.str(")") : String}

# LAW: a directory's node is its parts
law nar_directory_parts:
  for +es: List<&2, K.Item>
  {Nar.directory(es) == Nar.str("(") ++ Nar.str("type") ++ Nar.str("directory") ++ entries(es) ++ Nar.str(")")
    : String}
