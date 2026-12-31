# `U.reimport.many` makes each move's two starts once and tries the moves
# only on a line that begins an import: its lines are the lines each move
# gives (laws/RewriteGoesLineByLine.bend)
import Base
import ../../src/check/eq.bend as Eq
import ../../src/ledger/upgrade.bend as U

# a text that starts with a start followed by more starts with the start
law starts_left:
  for p: String
  for +q: String
  for s: String
  for e: {String.starts_with.go(String.append(p, q), s) == True{} : Bool}
  {String.starts_with.go(p, s) == True{} : Bool}

law starts_left.at:
  for +y: Char
  for +p: String
  for +q: String
  for +x: Char
  for +s: String
  for same: Bool
  for e: {String.starts_with.go.if(String.append(p, q), s, same) == True{} : Bool}
  for ih: {String.starts_with.go(String.append(p, q), s) == True{} : Bool}
    -> {String.starts_with.go(p, s) == True{} : Bool}
  {String.starts_with.go.if(p, s, same) == True{} : Bool}

def starts_left.at(_y, _p, _q, _x, _s, same, e, ih):
  match same:
    case True{}:
      ih(e)
    case False{}:
      Eq.bit.absurd(&2, {False{} == True{} : Bool}, e)

def starts_left(p, q, s, e):
  match p s:
    case SNil{} _:
      {==}
    case SCon{+y, +pt} SNil{}:
      Eq.bit.absurd(&2, {False{} == True{} : Bool}, e)
    case SCon{+y, +pt} SCon{+x, +st}:
      starts_left.at(y, pt, q, x, st, Char.is_eq(x, y), e, z => starts_left(pt, q, st, z))

# so a line that begins no import begins none of a hash
law no_import:
  for +line: String
  for +old: String
  for +off: {String.starts_with(line, "import ") == False{} : Bool}
  for b: Bool
  for e: {String.starts_with(line, U.reimport.head(old)) == b : Bool}
  {String.starts_with(line, U.reimport.head(old)) == False{} : Bool}

def no_import(line, old, off, b, e):
  match b:
    case False{}:
      e
    case True{}:
      Eq.bit.absurd(&2, {String.starts_with(line, U.reimport.head(old)) == False{} : Bool},
        Equal.trans(Bool, False{}, String.starts_with(line, "import "), True{},
          Equal.sym(Bool, String.starts_with(line, "import "), False{}, off),
          starts_left("import ", String.append(old, "/"), line, e)))

# a line a move does not name is left as it is
law keeps.arm:
  for b: Bool
  for +l: String
  for +o: String
  for +n: String
  for e: {String.starts_with(l, U.reimport.head(o)) == False{} : Bool}
  {U.reimport.line.go(U.reimport.hit(b, l, o), l, o, n) == l : String}

def keeps.arm(b, l, o, n, e):
  match b:
    case True{}:
      {==}
    case False{}:
      %Equal.sym(Bool, String.starts_with(l, U.reimport.head(o)), False{}, e)
        : {U.reimport.line.go(_, l, o, n) == l : String}
      {==}

law keeps:
  for +l: String
  for +o: String
  for +n: String
  for e: {String.starts_with(l, U.reimport.head(o)) == False{} : Bool}
  {U.reimport.line(l, o, n) == l : String}

def keeps(l, o, n, e):
  keeps.arm(String.is_empty(o), l, o, n, e)

# which every move leaves
law others_left:
  for ss: List<&2, U.Swap>
  for +line: String
  for +off: {String.starts_with(line, "import ") == False{} : Bool}
  {U.reimport.many.line(ss, line) == line : String}

def others_left(ss, line, off):
  match ss:
    case []:
      {==}
    case U.Swap{+old, +new} <> +t:
      %Equal.sym(String, U.reimport.line(line, old, new), line,
          keeps(line, old, new, no_import(line, old, off, String.starts_with(line, U.reimport.head(old)), {==})))
        : {U.reimport.many.line(t, _) == line : String}
      others_left(t, line, off)

# the starts made once are tried as the moves are
law turns_line:
  for ss: List<&2, U.Swap>
  for +line: String
  {U.reimport.turns(U.reimport.heads(ss), line) == U.reimport.many.line(ss, line) : String}

law turn_line:
  for hit: Bool
  for +line: String
  for +old: String
  for +new: String
  {U.reimport.turn(hit, line, U.reimport.head(old), U.reimport.head(new))
    == U.reimport.line.go(hit, line, old, new) : String}

def turn_line(hit, _line, _old, _new):
  match hit:
    case True{}:
      {==}
    case False{}:
      {==}

# one move, by whether it names a package
law turns_line.arm:
  for empty: Bool
  for +old: String
  for +new: String
  for +t: List<&2, U.Swap>
  for +line: String
  for ih: {U.reimport.turns(U.reimport.heads(t), U.reimport.line.go(U.reimport.hit(empty, line, old), line, old, new))
    == U.reimport.many.line(t, U.reimport.line.go(U.reimport.hit(empty, line, old), line, old, new)) : String}
  {U.reimport.turns(U.reimport.heads.put(empty,
      U.Swap{U.reimport.head(old), U.reimport.head(new)}, U.reimport.heads(t)), line)
    == U.reimport.many.line(t, U.reimport.line.go(U.reimport.hit(empty, line, old), line, old, new)) : String}

def turns_line.arm(empty, old, new, t, line, ih):
  match empty:
    case True{}:
      ih
    case False{}:
      %Equal.sym(String, U.reimport.turn(String.starts_with(line, U.reimport.head(old)), line,
            U.reimport.head(old), U.reimport.head(new)),
          U.reimport.line.go(String.starts_with(line, U.reimport.head(old)), line, old, new),
          turn_line(String.starts_with(line, U.reimport.head(old)), line, old, new))
        : {U.reimport.turns(U.reimport.heads(t), _)
            == U.reimport.many.line(t, U.reimport.line.go(String.starts_with(line, U.reimport.head(old)), line,
              old, new)) : String}
      ih

def turns_line(ss, line):
  match ss:
    case []:
      {==}
    case U.Swap{+old, +new} <> +t:
      turns_line.arm(String.is_empty(old), old, new, t, line,
        turns_line(t, U.reimport.line.go(U.reimport.hit(String.is_empty(old), line, old), line, old, new)))

# one line, by whether it begins an import
law fast_line:
  for imports: Bool
  for +ss: List<&2, U.Swap>
  for +line: String
  for e: {String.starts_with(line, "import ") == imports : Bool}
  {U.reimport.fast.line(imports, U.reimport.heads(ss), line) == U.reimport.many.line(ss, line) : String}

def fast_line(imports, ss, line, e):
  match imports:
    case True{}:
      turns_line(ss, line)
    case False{}:
      Equal.sym(String, U.reimport.many.line(ss, line), line, others_left(ss, line, e))

law fast_lines:
  for ls: List<&2, String>
  for +ss: List<&2, U.Swap>
  {U.reimport.fast.lines(U.reimport.heads(ss), ls) == U.reimport.many.lines(ss, ls) : List<&2, String>}

def fast_lines(ls, ss):
  match ls:
    case []:
      {==}
    case +h <> +t:
      Equal.trans(List<&2, String>,
        U.reimport.fast.line(String.starts_with(h, "import "), U.reimport.heads(ss), h)
          <> U.reimport.fast.lines(U.reimport.heads(ss), t),
        U.reimport.many.line(ss, h) <> U.reimport.fast.lines(U.reimport.heads(ss), t),
        U.reimport.many.line(ss, h) <> U.reimport.many.lines(ss, t),
        Equal.cong(String, List<&2, String>, x => x <> U.reimport.fast.lines(U.reimport.heads(ss), t),
          U.reimport.fast.line(String.starts_with(h, "import "), U.reimport.heads(ss), h),
          U.reimport.many.line(ss, h),
          fast_line(String.starts_with(h, "import "), ss, h, {==})),
        Equal.cong(List<&2, String>, List<&2, String>, x => U.reimport.many.line(ss, h) <> x,
          U.reimport.fast.lines(U.reimport.heads(ss), t), U.reimport.many.lines(ss, t), fast_lines(t, ss)))
