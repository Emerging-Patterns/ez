# reading a header line by line finds the modules a scan of the whole file
# finds
import Base
import ../../src/check/eq.bend as Eq
import ../../src/check/str.bend as Str
import ../../src/pkg/pkg.bend as K
import ../../laws/HeaderReadAsScanned.bend as L1

# the modules a scan in progress has found, last first
def found(st: K.Head) -> List<&2, String>:
  K.Head{_head, mods, _foreign} = st
  mods

# the lines still to scan, with the part of the first one already read, back
# to front, put back before it
def rejoin(line: String, ls: List<&2, String>) -> List<&2, String>:
  match ls:
    case []:
      [String.reverse(line)]
    case h <> t:
      String.reverse.go(line, h) <> t

# LAW: one line past the end of the header adds no module, when the lines
# after it add none
law ended.line:
  for stmt: K.Stmt
  for +ls: List<&2, String>
  for +mods: List<&2, String>
  for +foreign: List<&2, String>
  for rest: @fs: List<&2, String>
    -> {found(K.scan.walk(ls, K.Head{False{}, mods, fs})) == mods : List<&2, String>}
  {found(K.scan.walk(ls, K.scan.go(K.Head{False{}, mods, foreign}, stmt))) == mods
    : List<&2, String>}

def ended.line(stmt, _ls, _mods, foreign, rest):
  match stmt:
    case K.SNone{}:
      rest(foreign)
    case K.SForeign{at}:
      rest(at <> foreign)
    case K.SMod{_spec}:
      rest(foreign)
    case K.SBody{}:
      rest(foreign)

# LAW: once the header has ended, no line after it adds a module
law ended.walk:
  for ls: List<&2, String>
  for +mods: List<&2, String>
  for +foreign: List<&2, String>
  {found(K.scan.walk(ls, K.Head{False{}, mods, foreign})) == mods : List<&2, String>}

def ended.walk(ls, mods, foreign):
  match ls:
    case []:
      {==}
    case +h <> +t:
      ended.line(K.stmt_of(K.trim(h)), t, mods, foreign, fs => ended.walk(t, mods, fs))

# LAW: the last line, which nothing follows, is read as it is scanned
law last.line:
  for stmt: K.Stmt
  for +mods: List<&2, String>
  for foreign: List<&2, String>
  {K.header.line(stmt, mods, ms => ms) == found(K.scan.go(K.Head{True{}, mods, foreign}, stmt))
    : List<&2, String>}

def last.line(stmt, _mods, _foreign):
  match stmt:
    case K.SNone{}:
      {==}
    case K.SForeign{_at}:
      {==}
    case K.SMod{_spec}:
      {==}
    case K.SBody{}:
      {==}

# LAW: a line of the header with more after it is read as it is scanned, when
# the lines after it are
law next.line:
  for stmt: K.Stmt
  for +text: String
  for +mods: List<&2, String>
  for +foreign: List<&2, String>
  for rest: @ms: List<&2, String> -> @fs: List<&2, String>
    -> {K.header.go(text, False{}, "", ms)
      == found(K.scan.walk(String.lines(text), K.Head{True{}, ms, fs})) : List<&2, String>}
  {K.header.line(stmt, mods, ms => K.header.go(text, False{}, "", ms))
    == found(K.scan.walk(String.lines(text), K.scan.go(K.Head{True{}, mods, foreign}, stmt)))
    : List<&2, String>}

def next.line(stmt, text, mods, foreign, rest):
  match stmt:
    case K.SNone{}:
      rest(mods)(foreign)
    case K.SForeign{at}:
      rest(mods)(at <> foreign)
    case K.SMod{spec}:
      rest(spec <> mods)(foreign)
    case K.SBody{}:
      Equal.sym(List<&2, String>,
        found(K.scan.walk(String.lines(text), K.Head{False{}, mods, foreign})), mods,
        ended.walk(String.lines(text), mods, foreign))

# LAW: a character cut off the front of the lines is one more of the line read
law rejoin.push:
  for +line: String
  for ch: Char
  for ls: List<&2, String>
  {rejoin(SCon{ch, line}, ls) == rejoin(line, String.split.push(ch, ls)) : List<&2, String>}

def rejoin.push(_line, _ch, ls):
  match ls:
    case []:
      {==}
    case _h <> _t:
      {==}

# LAW: with nothing read of the first line, the lines are what they were
law rejoin.fin:
  for cut: Bool
  for ch: Char
  for ls: List<&2, String>
  {rejoin("", String.split.fin(ch, ls, cut)) == String.split.fin(ch, ls, cut)
    : List<&2, String>}

def rejoin.fin(cut, _ch, ls):
  match cut:
    case True{}:
      {==}
    case False{}:
      match ls:
        case []:
          {==}
        case _h <> _t:
          {==}

law rejoin.none:
  for text: String
  {rejoin("", String.lines(text)) == String.lines(text) : List<&2, String>}

def rejoin.none(text):
  match text:
    case SNil{}:
      {==}
    case SCon{+h, +t}:
      rejoin.fin(Char.is_eq(h, '\n'), h, String.lines(t))

# the lines still to scan once the one being read is passed over
def later(ls: List<&2, String>) -> List<&2, String>:
  match ls:
    case []:
      []
    case _h <> t:
      t

# the lines still to scan: those after the one being read when it is a
# comment, and with the part of it already read otherwise
def ahead(skip: Bool, line: String, ls: List<&2, String>) -> List<&2, String>:
  match skip:
    case True{}:
      later(ls)
    case False{}:
      rejoin(line, ls)

# LAW: one more character of a line passed over changes no later line
law later.push:
  for ch: Char
  for ls: List<&2, String>
  {later(String.split.push(ch, ls)) == later(ls) : List<&2, String>}

def later.push(_ch, ls):
  match ls:
    case []:
      {==}
    case _h <> _t:
      {==}

# LAW: a comment line names nothing
law hash.line:
  for ls: List<&2, String>
  for +mods: List<&2, String>
  for +foreign: List<&2, String>
  {found(K.scan.walk(rejoin("", String.split.push('#', ls)), K.Head{True{}, mods, foreign}))
    == found(K.scan.walk(later(ls), K.Head{True{}, mods, foreign})) : List<&2, String>}

def hash.line(ls, _mods, _foreign):
  match ls:
    case []:
      {==}
    case _h <> _t:
      {==}

# LAW: a character within a line is read as it is scanned, whether it opens a
# comment or not, when the text after it is
law read.more:
  for hash: Bool
  for +ch: Char
  for +text: String
  for +line: String
  for +mods: List<&2, String>
  for +foreign: List<&2, String>
  for e: {K.header.hash(line, ch) == hash : Bool}
  for rest: @sk: Bool -> @ln: String
    -> {K.header.go(text, sk, ln, mods)
      == found(K.scan.walk(ahead(sk, ln, String.lines(text)), K.Head{True{}, mods, foreign}))
      : List<&2, String>}
  {K.header.go(text, hash, SCon{ch, line}, mods)
    == found(K.scan.walk(rejoin(line, String.split.push(ch, String.lines(text))),
      K.Head{True{}, mods, foreign})) : List<&2, String>}

def read.more(hash, ch, text, line, mods, foreign, e, rest):
  match hash:
    case False{}:
      %rejoin.push(line, ch, String.lines(text))
        : {K.header.go(text, False{}, SCon{ch, line}, mods)
          == found(K.scan.walk(_, K.Head{True{}, mods, foreign})) : List<&2, String>}
      rest(False{})(SCon{ch, line})
    case True{}:
      match line:
        case SCon{+c, +t}:
          Eq.bit.absurd(&2, {K.header.go(text, True{}, SCon{ch, SCon{c, t}}, mods)
            == found(K.scan.walk(rejoin(SCon{c, t}, String.split.push(ch, String.lines(text))),
              K.Head{True{}, mods, foreign})) : List<&2, String>}, e)
        case SNil{}:
          %Equal.sym(Char, ch, '#', Str.char_eq_true(ch, '#', e))
            : {K.header.go(text, True{}, SCon{ch, ""}, mods)
              == found(K.scan.walk(rejoin("", String.split.push(_, String.lines(text))),
                K.Head{True{}, mods, foreign})) : List<&2, String>}
          %Equal.sym(List<&2, String>,
            found(K.scan.walk(rejoin("", String.split.push('#', String.lines(text))),
              K.Head{True{}, mods, foreign})),
            found(K.scan.walk(later(String.lines(text)), K.Head{True{}, mods, foreign})),
            hash.line(String.lines(text), mods, foreign))
            : {K.header.go(text, True{}, SCon{ch, ""}, mods) == _ : List<&2, String>}
          rest(True{})(SCon{ch, ""})

# LAW: one character is read as it is scanned, when the text after it is
law read.char:
  for ends: Bool
  for +ch: Char
  for +text: String
  for +line: String
  for +mods: List<&2, String>
  for +foreign: List<&2, String>
  for rest: @sk: Bool -> @ln: String -> @ms: List<&2, String> -> @fs: List<&2, String>
    -> {K.header.go(text, sk, ln, ms)
      == found(K.scan.walk(ahead(sk, ln, String.lines(text)), K.Head{True{}, ms, fs}))
      : List<&2, String>}
  {K.header.char(ends,
      _u => K.header.line(K.stmt_of(K.trim(String.reverse(line))), mods,
        ms => K.header.go(text, False{}, "", ms)),
      _v => K.header.go(text, K.header.hash(line, ch), SCon{ch, line}, mods))
    == found(K.scan.walk(rejoin(line, String.split.fin(ch, String.lines(text), ends)),
      K.Head{True{}, mods, foreign})) : List<&2, String>}

def read.char(ends, ch, text, line, mods, foreign, rest):
  match ends:
    case True{}:
      next.line(K.stmt_of(K.trim(String.reverse(line))), text, mods, foreign,
        ms => fs => (
          %rejoin.none(text)
            : {K.header.go(text, False{}, "", ms) == found(K.scan.walk(_, K.Head{True{}, ms, fs}))
              : List<&2, String>}
          rest(False{})("")(ms)(fs)))
    case False{}:
      read.more(K.header.hash(line, ch), ch, text, line, mods, foreign, {==},
        sk => ln => rest(sk)(ln)(mods)(foreign))

# LAW: and so is one of a comment, which only the end of its line matters to
law skip.char:
  for ends: Bool
  for +ch: Char
  for +text: String
  for +mods: List<&2, String>
  for +foreign: List<&2, String>
  for rest: @sk: Bool
    -> {K.header.go(text, sk, "", mods)
      == found(K.scan.walk(ahead(sk, "", String.lines(text)), K.Head{True{}, mods, foreign}))
      : List<&2, String>}
  {K.header.go(text, Bool.not(ends), "", mods)
    == found(K.scan.walk(later(String.split.fin(ch, String.lines(text), ends)),
      K.Head{True{}, mods, foreign})) : List<&2, String>}

def skip.char(ends, ch, text, mods, foreign, rest):
  match ends:
    case True{}:
      %rejoin.none(text)
        : {K.header.go(text, False{}, "", mods)
          == found(K.scan.walk(_, K.Head{True{}, mods, foreign})) : List<&2, String>}
      rest(False{})
    case False{}:
      %Equal.sym(List<&2, String>, later(String.split.push(ch, String.lines(text))),
        later(String.lines(text)), later.push(ch, String.lines(text)))
        : {K.header.go(text, True{}, "", mods)
          == found(K.scan.walk(_, K.Head{True{}, mods, foreign})) : List<&2, String>}
      rest(True{})

# LAW: a text is read as it is scanned, whatever was read before it
law read.text:
  for text: String
  for skip: Bool
  for +line: String
  for +mods: List<&2, String>
  for +foreign: List<&2, String>
  {K.header.go(text, skip, line, mods)
    == found(K.scan.walk(ahead(skip, line, String.lines(text)), K.Head{True{}, mods, foreign}))
    : List<&2, String>}

def read.text(text, skip, line, mods, foreign):
  match text skip:
    case SNil{} True{}:
      {==}
    case SNil{} False{}:
      last.line(K.stmt_of(K.trim(String.reverse(line))), mods, foreign)
    case SCon{+h, +t} True{}:
      skip.char(Char.is_eq(h, '\n'), h, t, mods, foreign,
        sk => read.text(t, sk, "", mods, foreign))
    case SCon{+h, +t} False{}:
      read.char(Char.is_eq(h, '\n'), h, t, line, mods, foreign,
        sk => ln => ms => fs => read.text(t, sk, ln, ms, fs))

# LAW: a finished scan gives the modules it found in source order
law finished:
  for st: K.Head
  {List.reverse(&2, String, found(st)) == K.scan.mods(K.scan.fin(st)) : List<&2, String>}

def finished(st):
  match st:
    case K.Head{_head, _mods, _foreign}:
      {==}

def L1.header_as_scanned(text):
  %finished(K.scan.walk(String.lines(text), K.Head{True{}, [], []}))
    : {K.header(text) == _ : List<&2, String>}
  %rejoin.none(text)
    : {K.header(text) == List.reverse(&2, String,
      found(K.scan.walk(_, K.Head{True{}, [], []}))) : List<&2, String>}
  Equal.cong(List<&2, String>, List<&2, String>, ms => List.reverse(&2, String, ms),
    K.header.go(text, False{}, "", []),
    found(K.scan.walk(rejoin("", String.lines(text)), K.Head{True{}, [], []})),
    read.text(text, False{}, "", [], []))
