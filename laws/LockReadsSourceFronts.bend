# `ez lock` and `ez doctor` read a project's sources no further than their
# headers, and come to what they come to on the whole files. A package is
# imported in a header, so the front of a file is enough once the line that
# ends the header is in it (`Front.ended`). When it is not, the file is read
# further, and in the end whole. A source that imports no package is let go as
# soon as it is read, and one under `.ez/` is not read. An `ez lock
# --upgrade` rewrites import lines, and at a workspace root a member's package
# is made of its whole files, so both read every file whole.
#
# This is internal behavior, not interface. Most of a source is past its
# header, and most sources import no package. If a front were taken for the
# whole header when it is not, a package could be missing from ez.lock.toml.
#
# What is read of a file is some of its first bytes, so the last character
# may be cut, and reads as U+FFFD (`Part`). That a read gives this is trusted
# in src/ez/app.bend.
import Base
import ../src/pkg/pkg.bend as K
import ../src/lock/front.bend as Front
import ../src/lock/world.bend as W
import ../src/lock/book.bend as Book
import ../src/lock/up.bend as Up
import ../src/lock/plan.bend as P
import ../src/ws/up.bend as U
import ../src/ws/workspace.bend as WS
import ../src/ws/doctor.bend as WsDoc
import ../src/doctor/world.bend as DW
import ../src/doctor/plan.bend as DP

# one committed file and how far it was read: its path, the characters read,
# whether one more was cut, and the rest of the file
type Part is Data:
  Part{at: String, front: String, cut: Bool, rest: String}

# the text a read gives of a file's first bytes
def got(front: String, cut: Bool) -> String:
  front ++ Bool.pick(String, cut, "\u{FFFD}", "")

# a source as it is read: its front, or the whole file when the header does
# not end in it
def source.read(part: Part) -> W.Source:
  Part{at, +front, +cut, rest} = part
  W.Source{at, Bool.pick(String, Front.ended(got(front, cut)), got(front, cut), front ++ rest)}

# the source git lists
def source.whole(part: Part) -> W.Source:
  Part{at, front, _cut, rest} = part
  W.Source{at, front ++ rest}

# a file's path
def part.at(part: Part) -> String:
  Part{at, _front, _cut, _rest} = part
  at

# what a file adds to the sources read: nothing when it is a committed
# package's, or imports no package
def put(vendored: Bool, src: W.Source, rest: List<&2, W.Source>) -> List<&2, W.Source>:
  match vendored:
    case True{}:
      rest
    case False{}:
      List.append(&2, W.Source, Front.kept(src), rest)

# the sources as they are read
def reads(ps: List<&2, Part>) -> List<&2, W.Source>:
  match ps:
    case []:
      []
    case +h <> t:
      put(Front.vendored(part.at(h)), source.read(h), reads(t))

# the sources as git lists them
def wholes(ps: List<&2, Part>) -> List<&2, W.Source>:
  match ps:
    case []:
      []
    case h <> t:
      source.whole(h) <> wholes(t)

# LAW: once the line that ends the header is read, what follows it changes no
# import
law header_ends_in_front:
  for text: String
  for +rest: String
  for e: {Front.ended(text) == True{} : Bool}
  {K.header(text ++ rest) == K.header(text) : List<&2, String>}

# LAW: a plain lock of a project of its own takes, on the sources as they are
# read and whatever has been answered, the step it takes on the whole files
law front_steps_same:
  for +only: String
  for +here: String
  for +ledger: Maybe<&2, Book.Book>
  for +ps: List<&2, Part>
  for +replies: List<&2, W.Reply>
  for +ups: List<&2, Up.Reply>
  {U.step(U.Alone{}, W.World{W.Args{False{}, only, here}, ledger, W.Listed{reads(ps)}, replies, ups})
    == U.step(U.Alone{}, W.World{W.Args{False{}, only, here}, ledger, W.Listed{wholes(ps)}, replies, ups})
    : P.Step}

# one answer to a question of the doctor's, or the sources, which it reads as
# a lock does
type Told is Data:
  Told{ask: DW.Ask, answer: DW.Answer}
  Read{ask: DW.Ask, parts: List<&2, Part>}

# the sources, as they are read or whole
def sources(fronts: Bool, ps: List<&2, Part>) -> DW.Answer:
  match fronts:
    case True{}:
      DW.Listed{W.Listed{reads(ps)}}
    case False{}:
      DW.Listed{W.Listed{wholes(ps)}}

# the answers a doctor's World holds, the sources in them read so
def told(+fronts: Bool, ts: List<&2, Told>) -> List<&2, DW.Reply>:
  match ts:
    case []:
      []
    case Told{ask, answer} <> t:
      DW.Reply{ask, answer} <> told(fronts, t)
    case Read{ask, ps} <> t:
      DW.Reply{ask, sources(fronts, ps)} <> told(fronts, t)

# LAW: the doctor of a project of its own takes, on the sources as they are
# read, the step it takes on the whole files: the same questions, and the same
# report
law doctor_front_steps_same:
  for +cc: String
  for +lib: String
  for +ledger: Maybe<&2, Book.Book>
  for +lock: Maybe<&2, String>
  for +ts: List<&2, Told>
  {WsDoc.step(WsDoc.Alone{}, DW.World{cc, lib, ledger, lock, told(True{}, ts)})
    == WsDoc.step(WsDoc.Alone{}, DW.World{cc, lib, ledger, lock, told(False{}, ts)}) : DP.Step}

# LAW: the fronts are enough only for a ledger that opens no workspace
law fronts_only_alone:
  for up: Bool
  for +book: Book.Book
  for e: {Front.enough(up, Some{book}) == True{} : Bool}
  {WS.spec.of(Book.text(book)) == WS.Lone{} : WS.Read}

# LAW: and never for an upgrade
law upgrade_reads_whole_files:
  for ledger: Maybe<&2, Book.Book>
  {Front.enough(True{}, ledger) == False{} : Bool}
