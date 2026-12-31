# proofs of laws/WalkFuelCountsFiles.bend
import Base
import ../src/check/eq.bend as Eq
import ../src/check/str.bend as Str
import ../src/pkg/path.bend as P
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

# a walk that is over stays as it is, whatever fuel is left
law over_stays:
  for fuel: Nat
  for +tree: K.Tree
  for +eb: String
  for +st: K.State
  for +over: {K.walk.done(st) == True{} : Bool}
  {K.walk(fuel, tree, eb, st) == st : K.State}

def over_stays(fuel, tree, eb, st, over):
  match fuel:
    case 0n:
      %Equal.sym(Bool, K.walk.done(st), True{}, over) : {K.walk.spent(_, st) == st : K.State}
      {==}
    case 1n+f:
      %Equal.sym(Bool, K.walk.done(st), True{}, over)
        : {K.walk.more(_, st, now => K.walk(f, tree, eb, K.step(tree, eb, now))) == st : K.State}
      {==}

# the walk over `a + b` steps, past its first `a`
def after(+b: Nat, +tree: K.Tree, +eb: String, +on: K.State) -> K.State:
  K.walk.more(K.walk.done(on), on, now => K.walk(b, tree, eb, now))

# a walk under `a + b` fuel is its first `a` steps and then the walk under `b`
law fuel_split:
  for a: Nat
  for +b: Nat
  for +tree: K.Tree
  for +eb: String
  for +st: K.State
  {K.walk(Nat.add(a, b), tree, eb, st) == after(b, tree, eb, K.walk.some(a, tree, eb, st)) : K.State}

# the first of `a` steps, taken or not as the walk is over or not
law fuel_split.step:
  for done: Bool
  for +f: Nat
  for +b: Nat
  for +tree: K.Tree
  for +eb: String
  for +st: K.State
  for +how: {K.walk.done(st) == done : Bool}
  for ih: {K.walk(Nat.add(f, b), tree, eb, K.step(tree, eb, st))
    == after(b, tree, eb, K.walk.some(f, tree, eb, K.step(tree, eb, st))) : K.State}
  {K.walk.more(done, st, now => K.walk(Nat.add(f, b), tree, eb, K.step(tree, eb, now)))
    == after(b, tree, eb, K.walk.more(done, st, now => K.walk.some(f, tree, eb, K.step(tree, eb, now))))
    : K.State}

def fuel_split.step(done, _f, b, tree, eb, st, how, ih):
  match done:
    case True{}:
      %Equal.sym(Bool, K.walk.done(st), True{}, how)
        : {st == K.walk.more(_, st, now => K.walk(b, tree, eb, now)) : K.State}
      {==}
    case False{}:
      ih

# no steps taken, the walk under `b` is what is left, over or not
law fuel_split.none:
  for done: Bool
  for +b: Nat
  for +tree: K.Tree
  for +eb: String
  for +st: K.State
  for +how: {K.walk.done(st) == done : Bool}
  {K.walk(b, tree, eb, st) == K.walk.more(done, st, now => K.walk(b, tree, eb, now)) : K.State}

def fuel_split.none(done, b, tree, eb, st, how):
  match done:
    case True{}:
      over_stays(b, tree, eb, st, how)
    case False{}:
      {==}

def fuel_split(a, b, tree, eb, st):
  match a:
    case 0n:
      fuel_split.none(K.walk.done(st), b, tree, eb, st, {==})
    case 1n++f:
      fuel_split.step(K.walk.done(st), f, b, tree, eb, st, {==}, fuel_split(f, b, tree, eb, K.step(tree, eb, st)))

# the walk that counts a file at a time is the walk under all the fuel
law filed_walks:
  for fs: List<&2, K.Source>
  for +tree: K.Tree
  for +eb: String
  for +st: K.State
  {K.walk.filed(fs, tree, eb, st) == K.walk(K.walk.fuel(fs), tree, eb, st) : K.State}

# past one file's steps, over or not
law filed_walks.on:
  for done: Bool
  for +t: List<&2, K.Source>
  for +tree: K.Tree
  for +eb: String
  for +on: K.State
  for ih: {K.walk.filed(t, tree, eb, on) == K.walk(K.walk.fuel(t), tree, eb, on) : K.State}
  {K.walk.more(done, on, now => K.walk.filed(t, tree, eb, now))
    == K.walk.more(done, on, now => K.walk(K.walk.fuel(t), tree, eb, now)) : K.State}

def filed_walks.on(done, _t, _tree, _eb, _on, ih):
  match done:
    case True{}:
      {==}
    case False{}:
      ih

def filed_walks(fs, tree, eb, st):
  match fs:
    case []:
      {==}
    case K.Source{_at, +text} <> +t:
      +on = K.walk.some(K.line.count(text), tree, eb, st)
      Equal.trans(K.State, K.walk.filed(K.Source{_at, text} <> t, tree, eb, st),
        after(K.walk.fuel(t), tree, eb, on),
        K.walk(K.walk.fuel(K.Source{_at, text} <> t), tree, eb, st),
        filed_walks.on(K.walk.done(on), t, tree, eb, on, filed_walks(t, tree, eb, on)),
        Equal.sym(K.State, K.walk(Nat.add(K.line.count(text), K.walk.fuel(t)), tree, eb, st),
          after(K.walk.fuel(t), tree, eb, on),
          fuel_split(K.line.count(text), K.walk.fuel(t), tree, eb, st)))

def Laws.fuel_as_needed(entry, fs):
  Equal.cong(K.State, K.Walked,
    s => K.made.all(K.Tree{True{}, fs, []}, entry, s),
    K.walk.filed(fs, K.Tree{True{}, fs, []}, P.base(entry), K.start(entry)),
    K.walk(K.walk.fuel(fs), K.Tree{True{}, fs, []}, P.base(entry), K.start(entry)),
    filed_walks(fs, K.Tree{True{}, fs, []}, P.base(entry), K.start(entry)))
