# proofs of laws/WalkFuelCountsFiles.bend
import Base
import ../src/check/eq.bend as Eq
import ../src/check/str.bend as Str
import ../src/pkg/pkg.bend as K
import ../laws/WalkFuelCountsFiles.bend as Laws

def Laws.read_counted(got, tree, _at):
  match got:
    case None{}:
      match tree:
        case K.Tree{_whole, _fs, _gone}:
          {==}
    case Some{_text}:
      match tree:
        case K.Tree{_whole, _fs, _gone}:
          {==}

# one step of the split adds a piece exactly where a line ends, given that
# there is a piece already
law piece_counted:
  for +h: Char
  for end: Bool
  for r: List<&2, String>
  for some: {List.is_empty(&2, String, r) == False{} : Bool}
  {K.line.more(end, List.length(&2, String, r))
    == List.length(&2, String, String.split.fin(h, r, end)) : Nat}

def piece_counted(h, end, r, some):
  match end:
    case True{}:
      {==}
    case False{}:
      match r:
        case []:
          Eq.bit.absurd2(&2, {K.line.more(False{}, List.length(&2, String, []))
            == List.length(&2, String, String.split.fin(h, [], False{})) : Nat}, some)
        case _x <> _xs:
          {==}

# a text splits into at least one piece
law piece_there:
  for text: String
  {List.is_empty(&2, String, String.split(text, '\n')) == False{} : Bool}

def piece_there(text):
  match text:
    case SNil{}:
      {==}
    case SCon{+h, t}:
      Str.fin_cons(h, String.split(t, '\n'), Char.is_eq(h, '\n'))

def Laws.lines_counted(text):
  match text:
    case SNil{}:
      {==}
    case SCon{+h, +t}:
      Equal.trans(Nat, K.line.more(Char.is_eq(h, '\n'), K.line.count(t)),
        K.line.more(Char.is_eq(h, '\n'), List.length(&2, String, String.lines(t))),
        List.length(&2, String, String.lines(SCon{h, t})),
        Equal.cong(Nat, Nat, n => K.line.more(Char.is_eq(h, '\n'), n), K.line.count(t),
          List.length(&2, String, String.lines(t)), Laws.lines_counted(t)),
        piece_counted(h, Char.is_eq(h, '\n'), String.split(t, '\n'), piece_there(t)))
