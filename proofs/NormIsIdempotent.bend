# proofs of laws/NormIsIdempotent.bend
import Base
import ../src/check/eq.bend as Eq
import ../src/check/str.bend as Str
import ../src/pkg/path.bend as Path
import ../laws/NormIsIdempotent.bend as Laws

# A normalisation keeps a list of components. Each is one that the walk kept
# in front of those before it, so walking the list again keeps the same list;
# and each names something and holds no `/`, so the text the list is written
# as splits back into it.

# whether a component names something and holds no `/`
def plain(+part: String) -> Bool:
  Bool.and(Bool.not(String.is_empty(part)), Str.clear(part, '/'))

# whether every component does
def plain.all(ps: List<&2, String>) -> Bool:
  match ps:
    case []:
      True{}
    case +hd <> tl:
      rest = plain.all(tl)
      Bool.and(plain(hd), rest)

# that the walk keeps a component in front of those it kept
def Kept(+abs: Bool, +out: List<&2, String>, +part: String) -> Data:
  {Path.norm.step(Path.Walk{abs, out}, part) == Path.Walk{abs, part <> out} : Path.Walk}

# that it kept every one
def KeptAll(+abs: Bool, out: List<&2, String>) -> Type:
  match out:
    case []:
      {True{} == True{} : Bool}
    case +hd <> +tl:
      Kept(abs, tl, hd) & KeptAll(abs, tl)

# LAW: a plain component is no skip, so one that is no climb is kept
law name_kept:
  for +abs: Bool
  for +out: List<&2, String>
  for +part: String
  for skip: {Bool.or(String.is_empty(part), String.eq(part, ".")) == False{} : Bool}
  for climb: {String.eq(part, "..") == False{} : Bool}
  Kept(abs, out, part)

def name_kept(abs, out, part, skip, climb):
  %Equal.sym(Bool, Bool.or(String.is_empty(part), String.eq(part, ".")), False{}, skip)
    : {Path.norm.go(Path.Walk{abs, out}, Bool.pick(Path.Comp, _, Path.CSkip{},
        Bool.pick(Path.Comp, String.eq(part, ".."), Path.CUp{}, Path.CName{part}))) == Path.Walk{abs, part <> out}
      : Path.Walk}
  %Equal.sym(Bool, String.eq(part, ".."), False{}, climb)
    : {Path.norm.go(Path.Walk{abs, out}, Bool.pick(Path.Comp, _, Path.CUp{}, Path.CName{part}))
      == Path.Walk{abs, part <> out} : Path.Walk}
  {==}

# LAW: a component that is not skipped names something
law named:
  for +part: String
  for skip: {Bool.or(String.is_empty(part), String.eq(part, ".")) == False{} : Bool}
  for clr: {Str.clear(part, '/') == True{} : Bool}
  {plain(part) == True{} : Bool}

def named(part, skip, clr):
  match part:
    case SNil{}:
      Eq.bit.absurd2(&2, {plain("") == True{} : Bool}, skip)
    case SCon{_ch, _tl}:
      clr

# LAW: a kept list is what walking it again keeps
law walked_again:
  for +abs: Bool
  for out: List<&2, String>
  for +ys: List<&2, String>
  for kept: KeptAll(abs, out)
  {Path.norm.walk(List.reverse.go(&2, String, out, ys), Path.Walk{abs, []})
    == Path.norm.walk(ys, Path.Walk{abs, out}) : Path.Walk}

def walked_again(abs, out, ys, kept):
  match out:
    case []:
      {==}
    case +hd <> +tl:
      (one, rest) = kept
      Equal.trans(Path.Walk,
        Path.norm.walk(List.reverse.go(&2, String, tl, hd <> ys), Path.Walk{abs, []}),
        Path.norm.walk(ys, Path.norm.step(Path.Walk{abs, tl}, hd)),
        Path.norm.walk(ys, Path.Walk{abs, hd <> tl}),
        walked_again(abs, tl, hd <> ys, rest),
        Equal.cong(Path.Walk, Path.Walk, w => Path.norm.walk(ys, w), Path.norm.step(Path.Walk{abs, tl}, hd),
          Path.Walk{abs, hd <> tl}, one))

# a walk that kept every component it holds, each a plain one
def Good(state: Path.Walk) -> Type:
  Path.Walk{+abs, +out} = state
  KeptAll(abs, out) & {plain.all(out) == True{} : Bool}

# LAW: a climb past what was kept leaves such a walk
law climb_good:
  for +abs: Bool
  for +hd: String
  for +tl: List<&2, String>
  for same: Bool
  for +es: {String.eq(hd, "..") == same : Bool}
  for kept: KeptAll(abs, hd <> tl)
  for +fine: {plain.all(hd <> tl) == True{} : Bool}
  Good(Path.Walk{abs, Path.up.back(same, hd, tl)})

def climb_good(abs, hd, tl, same, es, kept, fine):
  match same:
    case True{}:
      ((Equal.cong(Bool, Path.Walk, b => Path.Walk{abs, Path.up.back(b, hd, tl)}, String.eq(hd, ".."), True{}, es),
        kept), fine)
    case False{}:
      (_one, rest) = kept
      (rest, Eq.and.right(plain(hd), plain.all(tl), fine))

# LAW: so does one with nothing to climb off
law root_good:
  for abs: Bool
  Good(Path.Walk{abs, Path.up.root(abs)})

def root_good(abs):
  match abs:
    case True{}:
      ({==}, {==})
    case False{}:
      (({==}, {==}), {==})

# LAW: and so does one against whatever was kept
law up_good:
  for +abs: Bool
  for out: List<&2, String>
  for kept: KeptAll(abs, out)
  for +fine: {plain.all(out) == True{} : Bool}
  Good(Path.Walk{abs, Path.up(abs, out)})

def up_good(abs, out, kept, fine):
  match out:
    case []:
      root_good(abs)
    case +hd <> +tl:
      climb_good(abs, hd, tl, String.eq(hd, ".."), {==}, kept, fine)

# LAW: a component with no `/` leaves such a walk, with whether it is skipped
# and whether it climbs given
law step_good:
  for +abs: Bool
  for +out: List<&2, String>
  for +part: String
  for skip: Bool
  for climb: Bool
  for +ek: {Bool.or(String.is_empty(part), String.eq(part, ".")) == skip : Bool}
  for ec: {String.eq(part, "..") == climb : Bool}
  for +clr: {Str.clear(part, '/') == True{} : Bool}
  for kept: KeptAll(abs, out)
  for +fine: {plain.all(out) == True{} : Bool}
  Good(Path.norm.go(Path.Walk{abs, out}, Bool.pick(Path.Comp, skip, Path.CSkip{},
    Bool.pick(Path.Comp, climb, Path.CUp{}, Path.CName{part}))))

def step_good(abs, out, part, skip, climb, ek, ec, clr, kept, fine):
  match skip climb:
    case True{} _:
      (kept, fine)
    case False{} True{}:
      up_good(abs, out, kept, fine)
    case False{} False{}:
      ((name_kept(abs, out, part, ek, ec), kept),
        Str.and_true(plain(part), plain.all(out), named(part, ek, clr), fine))

# LAW: so a walk over components with no `/` leaves such a walk
law walk_good:
  for ps: List<&2, String>
  for state: Path.Walk
  for +clr: {Str.clear.all(ps, '/') == True{} : Bool}
  for good: Good(state)
  Good(Path.norm.walk(ps, state))

def walk_good(ps, state, clr, good):
  match ps:
    case []:
      good
    case +hd <> +tl:
      match state:
        case Path.Walk{+abs, +out}:
          (kept, +fine) = good
          walk_good(tl, Path.norm.step(Path.Walk{abs, out}, hd),
            Eq.and.right(Str.clear(hd, '/'), Str.clear.all(tl, '/'), clr),
            step_good(abs, out, hd, Bool.or(String.is_empty(hd), String.eq(hd, ".")), String.eq(hd, ".."), {==}, {==},
              Eq.and.left(Str.clear(hd, '/'), Str.clear.all(tl, '/'), clr), kept, fine))

# LAW: plain components are plain in the other order
law plain_reversed:
  for out: List<&2, String>
  for +ys: List<&2, String>
  for +fine: {plain.all(out) == True{} : Bool}
  for +rest: {plain.all(ys) == True{} : Bool}
  {plain.all(List.reverse.go(&2, String, out, ys)) == True{} : Bool}

def plain_reversed(out, ys, fine, rest):
  match out:
    case []:
      rest
    case +hd <> +tl:
      plain_reversed(tl, hd <> ys, Eq.and.right(plain(hd), plain.all(tl), fine),
        Str.and_true(plain(hd), plain.all(ys), Eq.and.left(plain(hd), plain.all(tl), fine), rest))

# LAW: and hold no `/`
law plain_clear:
  for ps: List<&2, String>
  for +fine: {plain.all(ps) == True{} : Bool}
  {Str.clear.all(ps, '/') == True{} : Bool}

def plain_clear(ps, fine):
  match ps:
    case []:
      {==}
    case +hd <> +tl:
      Str.and_true(Str.clear(hd, '/'), Str.clear.all(tl, '/'),
        Eq.and.right(Bool.not(String.is_empty(hd)), Str.clear(hd, '/'),
          Eq.and.left(plain(hd), plain.all(tl), fine)),
        plain_clear(tl, Eq.and.right(plain(hd), plain.all(tl), fine)))

# LAW: a relative path's first component is no `/` and no empty text
law relative_walked:
  for +hd: String
  for +tl: List<&2, String>
  for +fine: {plain.all(hd <> tl) == True{} : Bool}
  {Path.norm.walk(String.split(Path.norm.rel(String.join.go(tl, hd, "/")), '/'),
      Path.Walk{String.starts_with(Path.norm.rel(String.join.go(tl, hd, "/")), "/"), []})
    == Path.norm.walk(hd <> tl, Path.Walk{False{}, []}) : Path.Walk}

def relative_walked(hd, tl, fine):
  match hd:
    case SNil{}:
      Eq.bit.absurd(&2, {Path.norm.walk(String.split(Path.norm.rel(String.join.go(tl, "", "/")), '/'),
          Path.Walk{String.starts_with(Path.norm.rel(String.join.go(tl, "", "/")), "/"), []})
        == Path.norm.walk("" <> tl, Path.Walk{False{}, []}) : Path.Walk}, fine)
    case SCon{+ch, +cs}:
      +own = Eq.and.left(plain(SCon{ch, cs}), plain.all(tl), fine)
      +off = Eq.not.true(Char.is_eq(ch, '/'), Eq.and.left(Bool.not(Char.is_eq(ch, '/')), Str.clear(cs, '/'), own))
      %Equal.sym(String, String.join.go(tl, SCon{ch, cs}, "/"), SCon{ch, String.join.go(tl, cs, "/")},
        Str.join_go_cons(tl, cs, ch, "/"))
        : {Path.norm.walk(String.split(Path.norm.rel(_), '/'), Path.Walk{String.starts_with(Path.norm.rel(_), "/"), []})
          == Path.norm.walk(SCon{ch, cs} <> tl, Path.Walk{False{}, []}) : Path.Walk}
      %Equal.sym(Bool, Char.is_eq(ch, '/'), False{}, off)
        : {Path.norm.walk(String.split(SCon{ch, String.join.go(tl, cs, "/")}, '/'),
            Path.Walk{String.starts_with.go.if("", String.join.go(tl, cs, "/"), _), []})
          == Path.norm.walk(SCon{ch, cs} <> tl, Path.Walk{False{}, []}) : Path.Walk}
      %Str.join_go_cons(tl, cs, ch, "/")
        : {Path.norm.walk(String.split(_, '/'), Path.Walk{False{}, []})
          == Path.norm.walk(SCon{ch, cs} <> tl, Path.Walk{False{}, []}) : Path.Walk}
      Equal.cong(List<&2, String>, Path.Walk, x => Path.norm.walk(x, Path.Walk{False{}, []}),
        String.split(String.join.go(tl, SCon{ch, cs}, "/"), '/'), SCon{ch, cs} <> tl,
        Str.split_join(SCon{ch, cs}, tl, '/', plain_clear(SCon{ch, cs} <> tl, fine)))

# LAW: the text components are written as, walked, is the components walked
law text_walked:
  for +abs: Bool
  for ps: List<&2, String>
  for +fine: {plain.all(ps) == True{} : Bool}
  {Path.norm.walk(String.split(Path.norm.text(abs, String.join(ps, "/")), '/'),
      Path.Walk{String.starts_with(Path.norm.text(abs, String.join(ps, "/")), "/"), []})
    == Path.norm.walk(ps, Path.Walk{abs, []}) : Path.Walk}

def text_walked(abs, ps, fine):
  match abs:
    case True{}:
      match ps:
        case []:
          {==}
        case +hd <> +tl:
          +text = String.join.go(tl, hd, "/")
          %Equal.sym(List<&2, String>, String.split(SCon{'/', text}, '/'), "" <> (hd <> tl),
            Equal.trans(List<&2, String>, String.split(SCon{'/', text}, '/'), "" <> String.split(text, '/'),
              "" <> (hd <> tl), Str.split_sep('/', text),
              Equal.cong(List<&2, String>, List<&2, String>, x => "" <> x, String.split(text, '/'), hd <> tl,
                Str.split_join(hd, tl, '/', plain_clear(hd <> tl, fine)))))
            : {Path.norm.walk(_, Path.Walk{String.starts_with(SCon{'/', text}, "/"), []})
              == Path.norm.walk(hd <> tl, Path.Walk{True{}, []}) : Path.Walk}
          %Equal.sym(Bool, String.starts_with(text, ""), True{}, Eq.starts_nil(text))
            : {Path.norm.walk("" <> (hd <> tl), Path.Walk{_, []}) == Path.norm.walk(hd <> tl, Path.Walk{True{}, []})
              : Path.Walk}
          {==}
    case False{}:
      match ps:
        case []:
          {==}
        case +hd <> +tl:
          relative_walked(hd, tl, fine)

# LAW: so what such a walk is written as normalises to itself
law fin_again:
  for state: Path.Walk
  for good: Good(state)
  {Path.norm(Path.norm.fin(state)) == Path.norm.fin(state) : String}

def fin_again(state, good):
  match state:
    case Path.Walk{+abs, +out}:
      (kept, +fine) = good
      +back = List.reverse.go(&2, String, out, [])
      +text = Path.norm.text(abs, String.join(back, "/"))
      Equal.cong(Path.Walk, String, w => Path.norm.fin(w),
        Path.norm.walk(String.split(text, '/'), Path.Walk{String.starts_with(text, "/"), []}), Path.Walk{abs, out},
        Equal.trans(Path.Walk,
          Path.norm.walk(String.split(text, '/'), Path.Walk{String.starts_with(text, "/"), []}),
          Path.norm.walk(back, Path.Walk{abs, []}), Path.Walk{abs, out},
          text_walked(abs, back, plain_reversed(out, [], fine, {==})), walked_again(abs, out, [], kept)))

def Laws.norm_twice(path):
  +state : Path.Walk = Path.Walk{String.starts_with(path, "/"), []}
  fin_again(Path.norm.walk(String.split(path, '/'), state),
    walk_good(String.split(path, '/'), state, Str.split_clear(path, '/'), ({==}, {==})))

# LAW: a path that normalises to itself is read from no directory as it is,
# with whether it is kept given
law settled.path:
  for +path: String
  for kept: Bool
  for same: {Path.norm(path) == path : String}
  {Path.anchor.path(kept, "", path) == path : String}

def settled.path(_path, kept, same):
  match kept:
    case True{}:
      {==}
    case False{}:
      same

# LAW: and with whether it is a URL given
law settled:
  for +path: String
  for url: Bool
  for same: {Path.norm(path) == path : String}
  {Path.anchor.at(url, "", path) == path : String}

def settled(path, url, same):
  match url:
    case True{}:
      {==}
    case False{}:
      settled.path(path, Bool.or(String.starts_with(path, "/"), String.starts_with(path, "git@")), same)

# LAW: a source that is no URL, with whether it is kept given
law anchor_settled.path:
  for +here: String
  for +path: String
  for kept: Bool
  for eu: {String.contains(path, "://") == False{} : Bool}
  for ek: {Bool.or(String.starts_with(path, "/"), String.starts_with(path, "git@")) == kept : Bool}
  {Path.anchor("", Path.anchor.path(kept, here, path)) == Path.anchor.path(kept, here, path) : String}

def anchor_settled.path(here, path, kept, eu, ek):
  match kept:
    case True{}:
      %Equal.sym(Bool, String.contains(path, "://"), False{}, eu)
        : {Path.anchor.at(_, "", path) == path : String}
      %Equal.sym(Bool, Bool.or(String.starts_with(path, "/"), String.starts_with(path, "git@")), True{}, ek)
        : {Path.anchor.path(_, "", path) == path : String}
      {==}
    case False{}:
      +whole = Path.join.at(String.is_empty(here), here, path)
      settled(Path.norm(whole), String.contains(Path.norm(whole), "://"), Laws.norm_twice(whole))

# LAW: and any source, with whether it is a URL given
law anchor_settled.at:
  for +here: String
  for +path: String
  for url: Bool
  for +eu: {String.contains(path, "://") == url : Bool}
  {Path.anchor("", Path.anchor.at(url, here, path)) == Path.anchor.at(url, here, path) : String}

def anchor_settled.at(here, path, url, eu):
  match url:
    case True{}:
      %Equal.sym(Bool, String.contains(path, "://"), True{}, eu) : {Path.anchor.at(_, "", path) == path : String}
      {==}
    case False{}:
      anchor_settled.path(here, path, Bool.or(String.starts_with(path, "/"), String.starts_with(path, "git@")), eu,
        {==})

def Laws.anchor_settled(here, path):
  anchor_settled.at(here, path, String.contains(path, "://"), {==})
