# lock/front: how much of a project's source a lock has to read. A lock takes
# only the packages a source imports from it, and imports stand in the
# header, so a source is read to the end of its header and no further: the
# interpreter (`Run.read.front`) reads the front of the file, asks `ended`
# whether the header ends in it, and reads further when it does not.
# A source that imports no package is left out as soon as it is read, and one
# under `.ez/` is not read at all, since the lock leaves both out whatever
# they hold. The lock is then the one every whole source gives
# (laws/LockReadsSourceFronts.bend).
import Base
import ../pkg/pkg.bend as K
import ../ws/workspace.bend as WS
import ./book.bend as Book
import ./world.bend as W
import ./plan.bend as P

# whether a line ends the header, or else what the lines after it say
def ended.line(stmt: K.Stmt, rest: Unit -> Bool) -> Bool:
  match stmt:
    case K.SNone{}:
      rest(Unit{})
    case K.SForeign{_at}:
      rest(Unit{})
    case K.SMod{_spec}:
      rest(Unit{})
    case K.SBody{}:
      True{}

# a character that ends its line, or one more of the line. Both ways on
# arrive as thunks, so nothing after the header's end is read.
def ended.char(ends: Bool, line: Unit -> Bool, more: Unit -> Bool) -> Bool:
  match ends:
    case True{}:
      line(Unit{})
    case False{}:
      more(Unit{})

# whether the header ends in the rest of a text, read as `K.header.go` reads
# it: `line` is the line under way, back to front, and under `skip` it is a
# comment. The line that ends a header counts once its newline is read, so a
# text cut in the middle of a line, or of a character, says nothing of it.
def ended.go(text: String, skip: Bool, +line: String) -> Bool:
  match text skip:
    case SNil{} True{}:
      False{}
    case SNil{} False{}:
      False{}
    case SCon{+h, t} True{}:
      ended.go(t, Bool.not(Char.is_eq(h, '\n')), "")
    case SCon{+h, +t} False{}:
      ended.char(Char.is_eq(h, '\n'),
        _u => ended.line(K.stmt_of(K.trim(String.reverse(line))), _w => ended.go(t, False{}, "")),
        _v => ended.go(t, K.header.hash(line, h), SCon{h, line}))

# whether a text holds the whole line that ends its header, so that whatever
# follows it changes none of its imports
def ended(text: String) -> Bool:
  ended.go(text, False{}, "")

# whether a path is a committed package's, whose files are not the project's
# own sources
def vendored(+at: String) -> Bool:
  String.starts_with(at, ".ez/")

# a source read, or nothing when it imports no package
def kept(+src: W.Source) -> List<&2, W.Source>:
  P.sift([src])

# whether a ledger's text opens no workspace
def lone.read(rd: WS.Read) -> Bool:
  match rd:
    case WS.Lone{}:
      True{}
    case WS.Bad{_why}:
      False{}
    case WS.Root{_spec}:
      False{}

# whether a ledger is that of a project of its own
def lone(led: Maybe<&2, Book.Book>) -> Bool:
  match led:
    case None{}:
      True{}
    case Some{book}:
      lone.read(WS.spec.of(Book.text(book)))

# whether a lock may read the fronts alone: an upgrade rewrites import lines,
# and at a workspace root a member's package is made of its whole files
def enough(up: Bool, led: Maybe<&2, Book.Book>) -> Bool:
  match up:
    case True{}:
      False{}
    case False{}:
      lone(led)
