# reading a header line by line finds the modules a scan of the whole file
# finds
import Base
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
    -> {K.header.go(text, "", ms)
      == found(K.scan.walk(String.lines(text), K.Head{True{}, ms, fs})) : List<&2, String>}
  {K.header.line(stmt, mods, ms => K.header.go(text, "", ms))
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

# LAW: one character is read as it is scanned, when the text after it is
law read.char:
  for ends: Bool
  for +ch: Char
  for +text: String
  for +line: String
  for +mods: List<&2, String>
  for +foreign: List<&2, String>
  for rest: @ln: String -> @ms: List<&2, String> -> @fs: List<&2, String>
    -> {K.header.go(text, ln, ms)
      == found(K.scan.walk(rejoin(ln, String.lines(text)), K.Head{True{}, ms, fs}))
      : List<&2, String>}
  {K.header.char(ends,
      _u => K.header.line(K.stmt_of(K.trim(String.reverse(line))), mods,
        ms => K.header.go(text, "", ms)),
      _v => K.header.go(text, SCon{ch, line}, mods))
    == found(K.scan.walk(rejoin(line, String.split.fin(ch, String.lines(text), ends)),
      K.Head{True{}, mods, foreign})) : List<&2, String>}

def read.char(ends, ch, text, line, mods, foreign, rest):
  match ends:
    case True{}:
      next.line(K.stmt_of(K.trim(String.reverse(line))), text, mods, foreign,
        ms => fs => (
          %rejoin.none(text)
            : {K.header.go(text, "", ms) == found(K.scan.walk(_, K.Head{True{}, ms, fs}))
              : List<&2, String>}
          rest("")(ms)(fs)))
    case False{}:
      %rejoin.push(line, ch, String.lines(text))
        : {K.header.go(text, SCon{ch, line}, mods)
          == found(K.scan.walk(_, K.Head{True{}, mods, foreign})) : List<&2, String>}
      rest(SCon{ch, line})(mods)(foreign)

# LAW: a text is read as it is scanned, whatever was read before it
law read.text:
  for text: String
  for +line: String
  for +mods: List<&2, String>
  for +foreign: List<&2, String>
  {K.header.go(text, line, mods)
    == found(K.scan.walk(rejoin(line, String.lines(text)), K.Head{True{}, mods, foreign}))
    : List<&2, String>}

def read.text(text, line, mods, foreign):
  match text:
    case SNil{}:
      last.line(K.stmt_of(K.trim(String.reverse(line))), mods, foreign)
    case SCon{+h, +t}:
      read.char(Char.is_eq(h, '\n'), h, t, line, mods, foreign,
        ln => ms => fs => read.text(t, ln, ms, fs))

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
    K.header.go(text, "", []),
    found(K.scan.walk(rejoin("", String.lines(text)), K.Head{True{}, [], []})),
    read.text(text, "", [], []))
