# proofs of laws/ReadTextIsBytes.bend
import Base
import ../src/check/str.bend as Str
import ../src/io/file.bend as FFile
import ../laws/ReadTextIsBytes.bend as Laws

def Laws.write_read(_s):
  {==}

# LAW: older chunks go in front of what was put together so far
law joined_in_order:
  for older: List<&2, String>
  for +text: String
  for +acc: List<&2, String>
  for e: {text == String.concat(acc) : String}
  {FFile.slurp.join(older, text) == String.concat(List.reverse.go(&2, String, older, acc)) : String}

def joined_in_order(older, text, acc, e):
  match older:
    case []:
      e
    case +h <> +t:
      joined_in_order(t, h ++ text, h <> acc,
        Equal.cong(String, String, x => h ++ x, text, String.concat(acc), e))

def Laws.chunks_in_order(acc):
  match acc:
    case []:
      {==}
    case +h <> +t:
      joined_in_order(t, h, [h], Equal.sym(String, h ++ "", h, Str.append_nil(h)))
