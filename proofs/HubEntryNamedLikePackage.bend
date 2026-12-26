# proofs of laws/HubEntryNamedLikePackage.bend
import Base
import ../src/check/eq.bend as Eq
import ../src/check/str.bend as Str
import ../src/pkg/pkg.bend as K
import ../src/pkg/entry.bend as Ent
import ../laws/HubEntryNamedLikePackage.bend as Laws

def Laws.entry_main(part, fs, e):
  %e : {Ent.main.or(_, part, fs) == "main.bend" : String}
  {==}

def Laws.entry_named(part, fs, e, some):
  +at = Ent.first.held(Ent.names(part), fs)
  %e : {Ent.main.or(_, part, fs) == at : String}
  %some : {Ent.one.of(Bool.not(_), at, _u => Ent.first(fs)) == at : String}
  {==}

def Laws.named_taken(c, t, fs, e):
  %e : {Ent.one.of(_, c, _u => Ent.first.held(t, fs)) == c : String}
  {==}

def Laws.named_passed(c, t, fs, e):
  %e : {Ent.one.of(_, c, _u => Ent.first.held(t, fs)) == Ent.first.held(t, fs) : String}
  {==}

# ---------------------------------------------------------------------------
# the files a name names

# LAW: a word and a dash in front of a name are one more piece in front of
# the name's
law split_word:
  for +word: String
  for +rest: String
  for +one: {Str.clear(word, '-') == True{} : Bool}
  {String.split(String.append(word, SCon{'-', rest}), '-')
    == word <> String.split(rest, '-') : List<&2, String>}

def split_word(word, rest, one):
  Equal.trans(List<&2, String>,
    String.split(String.append(word, SCon{'-', rest}), '-'),
    String.append(word, SNil{}) <> String.split(rest, '-'),
    word <> String.split(rest, '-'),
    Str.split_front(word, SCon{'-', rest}, '-', SNil{}, String.split(rest, '-'), one,
      Str.split_sep('-', rest)),
    Equal.cong(String, List<&2, String>, w => w <> String.split(rest, '-'),
      String.append(word, SNil{}), word, Str.append_nil(word)))

def Laws.names_dashed(word, rest, one):
  +whole = String.append(word, SCon{'-', rest})
  +ps : List<&2, String> = word <> String.split(rest, '-')
  Equal.trans(List<&2, String>, Ent.names(whole), Ent.names.of(ps),
    String.append(whole, ".bend") <> Ent.names(rest),
    Equal.cong(List<&2, String>, List<&2, String>, qs => Ent.names.of(qs),
      String.split(whole, '-'), ps, split_word(word, rest, one)),
    Equal.cong(String, List<&2, String>, w => String.append(w, ".bend") <> Ent.names(rest),
      String.join(ps, "-"), whole,
      Equal.trans(String, String.join(ps, "-"), String.join(String.split(whole, '-'), "-"), whole,
        Equal.cong(List<&2, String>, String, qs => String.join(qs, "-"), ps,
          String.split(whole, '-'),
          Equal.sym(List<&2, String>, String.split(whole, '-'), ps, split_word(word, rest, one))),
        Str.join_split(whole, '-'))))

def Laws.names_plain(word, one):
  Equal.cong(List<&2, String>, List<&2, String>, qs => Ent.names.of(qs),
    String.split(word, '-'), [word], Str.split_one(word, '-', one))

# ---------------------------------------------------------------------------
# what is picked is held

# LAW: a test that holds makes any `or` it is second in hold
law or_true:
  for b: Bool
  {Bool.or(b, True{}) == True{} : Bool}

def or_true(b):
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

# LAW: a package holds its first file
law holds_head:
  for +h: K.Item
  for +t: List<&2, K.Item>
  {Ent.holds(h <> t, K.file.at(h)) == True{} : Bool}

def holds_head(h, t):
  +at = K.file.at(h)
  %Equal.sym(Bool, String.eq(at, at), True{}, Eq.string_eq_self(at))
    : {Bool.or(_, Ent.holds(t, at)) == True{} : Bool}
  {==}

# LAW: and whatever the rest of it holds
law holds_tail:
  for +h: K.Item
  for +t: List<&2, K.Item>
  for +at: String
  for e: {Ent.holds(t, at) == True{} : Bool}
  {Ent.holds(h <> t, at) == True{} : Bool}

def holds_tail(h, t, at, e):
  %Equal.sym(Bool, Ent.holds(t, at), True{}, e)
    : {Bool.or(String.eq(K.file.at(h), at), _) == True{} : Bool}
  or_true(String.eq(K.file.at(h), at))

# LAW: one step of the scan for a file that will do: this one, or the rest's
law top_held.at:
  for k: Bool
  for +code: Bool
  for +h: K.Item
  for +t: List<&2, K.Item>
  for go: {String.is_empty(Ent.top(code, t)) == False{} : Bool} ->
    {Ent.holds(t, Ent.top(code, t)) == True{} : Bool}
  for some: {String.is_empty(Ent.one.of(k, K.file.at(h), _u => Ent.top(code, t))) == False{} : Bool}
  {Ent.holds(h <> t, Ent.one.of(k, K.file.at(h), _u => Ent.top(code, t))) == True{} : Bool}

def top_held.at(k, code, h, t, go, some):
  match k:
    case True{}:
      holds_head(h, t)
    case False{}:
      holds_tail(h, t, Ent.top(code, t), go(some))

# LAW: the first file that will do is held
law top_held:
  for +code: Bool
  for fs: List<&2, K.Item>
  for some: {String.is_empty(Ent.top(code, fs)) == False{} : Bool}
  {Ent.holds(fs, Ent.top(code, fs)) == True{} : Bool}

def top_held(code, fs, some):
  match fs:
    case []:
      Eq.bit.absurd2(&2, {Ent.holds([], "") == True{} : Bool}, some)
    case +h <> +t:
      top_held.at(Ent.fits(code, K.file.at(h)), code, h, t, e => top_held(code, t, e), some)

# LAW: one step of the scan of the files a name names
law named_held.at:
  for k: Bool
  for +c: String
  for +t: List<&2, String>
  for +fs: List<&2, K.Item>
  for ek: {Ent.holds(fs, c) == k : Bool}
  for go: {String.is_empty(Ent.first.held(t, fs)) == False{} : Bool} ->
    {Ent.holds(fs, Ent.first.held(t, fs)) == True{} : Bool}
  for some: {String.is_empty(Ent.one.of(k, c, _u => Ent.first.held(t, fs))) == False{} : Bool}
  {Ent.holds(fs, Ent.one.of(k, c, _u => Ent.first.held(t, fs))) == True{} : Bool}

def named_held.at(k, _c, _t, _fs, ek, go, some):
  match k:
    case True{}:
      ek
    case False{}:
      go(some)

# LAW: the file a name names is held
law named_held:
  for cs: List<&2, String>
  for +fs: List<&2, K.Item>
  for some: {String.is_empty(Ent.first.held(cs, fs)) == False{} : Bool}
  {Ent.holds(fs, Ent.first.held(cs, fs)) == True{} : Bool}

def named_held(cs, fs, some):
  match cs:
    case []:
      Eq.bit.absurd2(&2, {Ent.holds(fs, "") == True{} : Bool}, some)
    case +c <> +t:
      named_held.at(Ent.holds(fs, c), c, t, fs, {==}, e => named_held(t, fs, e), some)

# LAW: of two paths that are held when they are anything, so is the first that
# is
law else_held:
  for b: Bool
  for +found: String
  for +rest: String
  for +fs: List<&2, K.Item>
  for eb: {String.is_empty(found) == b : Bool}
  for one: {String.is_empty(found) == False{} : Bool} -> {Ent.holds(fs, found) == True{} : Bool}
  for two: {String.is_empty(rest) == False{} : Bool} -> {Ent.holds(fs, rest) == True{} : Bool}
  for some: {String.is_empty(Ent.one.of(Bool.not(b), found, _u => rest)) == False{} : Bool}
  {Ent.holds(fs, Ent.one.of(Bool.not(b), found, _u => rest)) == True{} : Bool}

def else_held(b, _found, _rest, _fs, eb, one, two, some):
  match b:
    case True{}:
      two(some)
    case False{}:
      one(eb)

# LAW: the first file is held
law first_held:
  for +fs: List<&2, K.Item>
  for some: {String.is_empty(Ent.first(fs)) == False{} : Bool}
  {Ent.holds(fs, Ent.first(fs)) == True{} : Bool}

def first_held(fs, some):
  else_held(String.is_empty(Ent.top(True{}, fs)), Ent.top(True{}, fs), Ent.top(False{}, fs), fs,
    {==}, e => top_held(True{}, fs, e), e => top_held(False{}, fs, e), some)

# LAW: whether or not the package holds a `main.bend`
law entry_held.at:
  for k: Bool
  for +part: String
  for +fs: List<&2, K.Item>
  for ek: {Ent.holds(fs, "main.bend") == k : Bool}
  for some: {String.is_empty(Ent.main.or(k, part, fs)) == False{} : Bool}
  {Ent.holds(fs, Ent.main.or(k, part, fs)) == True{} : Bool}

def entry_held.at(k, part, fs, ek, some):
  match k:
    case True{}:
      ek
    case False{}:
      +at = Ent.first.held(Ent.names(part), fs)
      else_held(String.is_empty(at), at, Ent.first(fs), fs, {==},
        e => named_held(Ent.names(part), fs, e), e => first_held(fs, e), some)

def Laws.entry_held(part, fs, some):
  entry_held.at(Ent.holds(fs, "main.bend"), part, fs, {==}, some)

# ---------------------------------------------------------------------------
# a gate file comes last

# LAW: a path that will do is not empty
law fits_some:
  for +at: String
  for e: {Ent.fits(True{}, at) == True{} : Bool}
  {String.is_empty(at) == False{} : Bool}

def fits_some(at, e):
  match at:
    case SNil{}:
      Eq.bit.absurd(&2, {String.is_empty(SNil{}) == False{} : Bool}, e)
    case SCon{_h, _t}:
      {==}

# LAW: a file that is not the first is in the rest
law held_rest:
  for q: Bool
  for +x: String
  for +at: String
  for +t: List<&2, K.Item>
  for eq: {String.eq(x, at) == q : Bool}
  for no: {Ent.fits(True{}, x) == False{} : Bool}
  for code: {Ent.fits(True{}, at) == True{} : Bool}
  for held: {Bool.or(q, Ent.holds(t, at)) == True{} : Bool}
  {Ent.holds(t, at) == True{} : Bool}

def held_rest(q, x, at, t, eq, no, code, held):
  match q:
    case True{}:
      Eq.bit.absurd(&2, {Ent.holds(t, at) == True{} : Bool},
        Equal.trans(Bool, False{}, Ent.fits(True{}, x), True{},
          Equal.sym(Bool, Ent.fits(True{}, x), False{}, no),
          Equal.trans(Bool, Ent.fits(True{}, x), Ent.fits(True{}, at), True{},
            Equal.cong(String, Bool, p => Ent.fits(True{}, p), x, at,
              Str.string_eq_true(x, at, eq)), code)))
    case False{}:
      held

# LAW: one step of the scan for a file that is not a gate file
law code_found.at:
  for k: Bool
  for +h: K.Item
  for +at: String
  for +t: List<&2, K.Item>
  for ek: {Ent.fits(True{}, K.file.at(h)) == k : Bool}
  for go: {Ent.holds(t, at) == True{} : Bool} -> {Ent.fits(True{}, Ent.top(True{}, t)) == True{} : Bool}
  for held: {Ent.holds(h <> t, at) == True{} : Bool}
  for code: {Ent.fits(True{}, at) == True{} : Bool}
  {Ent.fits(True{}, Ent.one.of(k, K.file.at(h), _u => Ent.top(True{}, t))) == True{} : Bool}

def code_found.at(k, h, at, t, ek, go, held, code):
  match k:
    case True{}:
      ek
    case False{}:
      go(held_rest(String.eq(K.file.at(h), at), K.file.at(h), at, t, {==}, ek, code, held))

# LAW: a package that holds such a file has one found
law code_found:
  for fs: List<&2, K.Item>
  for +at: String
  for held: {Ent.holds(fs, at) == True{} : Bool}
  for +code: {Ent.fits(True{}, at) == True{} : Bool}
  {Ent.fits(True{}, Ent.top(True{}, fs)) == True{} : Bool}

def code_found(fs, at, held, code):
  match fs:
    case []:
      Eq.bit.absurd(&2, {Ent.fits(True{}, "") == True{} : Bool}, held)
    case +h <> +t:
      code_found.at(Ent.fits(True{}, K.file.at(h)), h, at, t, {==},
        e => code_found(t, at, e, code), held, code)

def Laws.entry_not_gate(part, fs, at, main, named, held, code):
  +found = Ent.top(True{}, fs)
  +fits = code_found(fs, at, held, code)
  %main : {Ent.fits(True{}, Ent.main.or(_, part, fs)) == True{} : Bool}
  %named : {Ent.fits(True{}, Ent.one.of(Bool.not(_), Ent.first.held(Ent.names(part), fs),
    _u => Ent.first(fs))) == True{} : Bool}
  %Equal.sym(Bool, String.is_empty(found), False{}, fits_some(found, fits))
    : {Ent.fits(True{}, Ent.one.of(Bool.not(_), found, _u => Ent.top(False{}, fs))) == True{} : Bool}
  fits
