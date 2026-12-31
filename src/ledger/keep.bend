# ledger/keep: an ez.toml that exists, written again. ez's planners say what a
# ledger is to mean by rendering it from the model (ledger/render.bend), which
# knows nothing of comments, of keys ez never writes, or of the order and
# spacing a person chose. `keep` changes the file that is there only where that
# rendering and the rendering of the old file differ, and leaves every other
# line as it is (laws/RewriteKeepsTheLedger.bend). It is pure: lock/run.bend
# reads the file and writes what this says.
import Base
import emerging-eztoml@0.11.0.0/main.bend as E
import ../toml/toml.bend as T
import ./manifest.bend as M
import ./render.bend as Rend
import ../ws/workspace.bend as W
import ../ws/up.bend as Up

# ---------------------------------------------------------------------------
# what a ledger means

# a ledger that was read, rendered; "" when it was not
def canon.read(rd: M.Read) -> String:
  match rd:
    case M.Bad{_why}:
      ""
    case M.Good{m}:
      Rend.show(m)

# the same of a workspace root's, with its `[workspace]` table
def canon.root(rd: M.Read, +spec: W.Spec, root: W.Root) -> String:
  match rd:
    case M.Bad{_why}:
      ""
    case M.Good{m}:
      Up.root.text(m, spec, root)

# by what the text says of a workspace
def canon.at(rd: W.Read, +text: String) -> String:
  match rd:
    case W.Lone{}:
      canon.read(M.parse(text))
    case W.Root{spec}:
      canon.root(M.parse(text), spec, W.root.of(text))
    case W.Bad{_why}:
      ""

# what a ledger means, as ez writes it: "" for a text that is no ledger
def canon(+text: String) -> String:
  canon.at(W.spec.of(text), text)

# ---------------------------------------------------------------------------
# the lines of a file, and the statements they make. A statement is the
# shortest run of lines the TOML reader takes on its own: a line, but for an
# array or a string that runs over several.

# a character in front of the first line
def lines.join(ch: Char, rest: List<&2, String>) -> List<&2, String>:
  match rest:
    case []:
      [SCon{ch, SNil{}}]
    case hd <> tl:
      SCon{ch, hd} <> tl

# a character in front of the first line, unless the character ends a line
def lines.put(ends: Bool, ch: Char, rest: List<&2, String>) -> List<&2, String>:
  match ends:
    case True{}:
      SCon{ch, SNil{}} <> rest
    case False{}:
      lines.join(ch, rest)

# a text's lines, each with what ends it
def lines(text: String) -> List<&2, String>:
  match text:
    case SNil{}:
      []
    case SCon{+h, t}:
      lines.put(Char.is_eq(h, '\n'), h, lines(t))

# whether the reader takes a text on its own
def whole(text: String) -> Bool:
  String.is_empty(E.bad(E.parse(text)))

# a statement in front of the rest, once it is whole
def stmts.put(ok: Bool, stmt: String, rest: List<&2, String>) -> List<&2, String>:
  match ok:
    case True{}:
      stmt <> rest
    case False{}:
      rest

# lines gathered into statements, `acc` what is gathered so far
def stmts(ls: List<&2, String>, +acc: String) -> List<&2, String>:
  match ls:
    case []:
      Bool.pick(List<&2, String>, String.is_empty(acc), [], [acc])
    case hd <> tl:
      +run = String.append(acc, hd)
      +ok = whole(run)
      stmts.put(ok, run, stmts(tl, Bool.pick(String, ok, "", run)))

# what a statement is
type Stmt is Data:
  KBlank{}
  KNote{}
  KHead{}
  KPair{}

# a character that is only spacing
def space(+ch: Char) -> Bool:
  Bool.or(Char.is_eq(ch, ' '), Bool.or(Char.is_eq(ch, '\t'),
    Bool.or(Char.is_eq(ch, '\r'), Char.is_eq(ch, '\n'))))

# what a statement opening on this character is
def kind.of(+ch: Char) -> Stmt:
  Bool.pick(Stmt, Char.is_eq(ch, '#'), KNote{}, Bool.pick(Stmt, Char.is_eq(ch, '['), KHead{}, KPair{}))

# a statement is read by its first character that is no spacing
def kind.at(blank: Bool, kind: Stmt, rest: Stmt) -> Stmt:
  match blank:
    case True{}:
      rest
    case False{}:
      kind

# what a statement is
def kind(text: String) -> Stmt:
  match text:
    case SNil{}:
      KBlank{}
    case SCon{+h, t}:
      kind.at(space(h), kind.of(h), kind(t))

# the last of the sections a header opens
def name.last(ss: List<&2, T.Sect>, +found: String) -> String:
  match ss:
    case []:
      found
    case T.Sect{n, _ps} <> tl:
      name.last(tl, n)

# the key of a statement's pair
def name.key(rows: List<&2, E.Val>) -> String:
  match rows:
    case E.VPair{name, _val} <> _tl:
      name
    case _:
      ""

# what a statement is named: a header by its table, a pair by its key
def name(kind: Stmt, +text: String) -> String:
  match kind:
    case KHead{}:
      name.last(T.sects(T.parse(text)), "")
    case KPair{}:
      name.key(E.root(E.parse(text)))
    case KBlank{}:
      ""
    case KNote{}:
      ""

# ---------------------------------------------------------------------------
# a file as its sections

# one key: the blank lines and comments that stand alone above it, the
# comments directly above it, its name and its statement
type Entry is Data:
  Entry{above: String, note: String, name: String, text: String}

# one section: what stands alone above it, the comments directly above its
# header, its name, its header and its keys. What stands before the first
# header as pairs is a section with no name and no header.
type Block is Data:
  Block{gap: String, lead: String, name: String, head: String, keys: List<&2, Entry>}

# a file: its sections, and what stands after the last of them
type Sheet is Data:
  Sheet{sects: List<&2, Block>, tail: String}

# the statements read from somewhere on: the keys before the next header, the
# sections from there, and what stands after the last
type Scan is Data:
  Scan{keys: List<&2, Entry>, sects: List<&2, Block>, tail: String}

# a file's sections
def Sheet.sects(sheet: Sheet) -> List<&2, Block>:
  Sheet{sects, _tail} = sheet
  sects

# what stands after the last of them
def Sheet.tail(sheet: Sheet) -> String:
  Sheet{_sects, tail} = sheet
  tail

# a blank line makes what stood directly above stand alone
def next.above(kind: Stmt, above: String, note: String, text: String) -> String:
  match kind:
    case KBlank{}:
      String.append(above, String.append(note, text))
    case KNote{}:
      above
    case KHead{}:
      ""
    case KPair{}:
      ""

# comments gather until something else follows
def next.note(kind: Stmt, note: String, text: String) -> String:
  match kind:
    case KNote{}:
      String.append(note, text)
    case KBlank{}:
      ""
    case KHead{}:
      ""
    case KPair{}:
      ""

# whether a header has been read
def next.seen(kind: Stmt, seen: Bool) -> Bool:
  match kind:
    case KHead{}:
      True{}
    case KBlank{}:
      seen
    case KNote{}:
      seen
    case KPair{}:
      seen

# a section, its comments its own but for the first header's, which stand
# whatever becomes of the section
def sect.open(
  seen: Bool,
  above: String,
  note: String,
  name: String,
  head: String,
  keys: List<&2, Entry>
) -> Block:
  match seen:
    case True{}:
      Block{above, note, name, head, keys}
    case False{}:
      Block{String.append(above, note), "", name, head, keys}

# one statement in front of what follows it
def read.put(
  kind: Stmt,
  +text: String,
  above: String,
  note: String,
  seen: Bool,
  rest: Scan
) -> Scan:
  match kind:
    case KBlank{}:
      rest
    case KNote{}:
      rest
    case KHead{}:
      Scan{keys, sects, tail} = rest
      Scan{[], sect.open(seen, above, note, name(KHead{}, text), text, keys) <> sects, tail}
    case KPair{}:
      Scan{keys, sects, tail} = rest
      Scan{Entry{above, note, name(KPair{}, text), text} <> keys, sects, tail}

# statements read, `above` and `note` what stands over the next
def read(ss: List<&2, String>, +above: String, +note: String, +seen: Bool) -> Scan:
  match ss:
    case []:
      Scan{[], [], String.append(above, note)}
    case +hd <> tl:
      +k = kind(hd)
      read.put(k, hd, above, note, seen,
        read(tl, next.above(k, above, note, hd), next.note(k, note, hd), next.seen(k, seen)))

# the pairs before the first header, as a section of their own
def file.of(rd: Scan) -> Sheet:
  match rd:
    case Scan{keys, sects, tail}:
      match keys:
        case []:
          Sheet{sects, tail}
        case hd <> tl:
          Sheet{Block{"", "", "", "", hd <> tl} <> sects, tail}

# a text as its sections
def split(text: String) -> Sheet:
  file.of(read(stmts(lines(text), ""), "", "", False{}))

# ---------------------------------------------------------------------------
# a file's text

# a key as it stands in a file
def key.text(key: Entry) -> String:
  Entry{above, note, _name, text} = key
  String.append(above, String.append(note, text))

# every key, in order
def keys.text(ks: List<&2, Entry>) -> String:
  match ks:
    case []:
      ""
    case hd <> tl:
      String.append(key.text(hd), keys.text(tl))

# a section without what stands alone above it: what goes where it goes
def body(sect: Block) -> String:
  Block{_gap, lead, _name, head, keys} = sect
  String.append(lead, String.append(head, keys.text(keys)))

# what stands alone above a section
def sect.gap(sect: Block) -> String:
  Block{gap, _lead, _name, _head, _keys} = sect
  gap

# a section as it stands in a file
def sect.text(+sect: Block) -> String:
  String.append(sect.gap(sect), body(sect))

# a section's name
def sect.name(sect: Block) -> String:
  Block{_gap, _lead, name, _head, _keys} = sect
  name

# a section's header
def sect.head(sect: Block) -> String:
  Block{_gap, _lead, _name, head, _keys} = sect
  head

# a section's keys
def sect.keys(sect: Block) -> List<&2, Entry>:
  Block{_gap, _lead, _name, _head, keys} = sect
  keys

# ---------------------------------------------------------------------------
# the value of one pair, apart from what is around it

# a text cut in two
type Cut is Data:
  Cut{taken: String, rest: String}

# one character in front of what was taken
def cut.put(ch: Char, cut: Cut) -> Cut:
  Cut{taken, rest} = cut
  Cut{SCon{ch, taken}, rest}

# this character and the rest, or the cut before it
def cut.stop(stop: Bool, ch: Char, tail: String, more: Cut) -> Cut:
  match stop:
    case True{}:
      Cut{SNil{}, SCon{ch, tail}}
    case False{}:
      cut.put(ch, more)

# the leading spaces and tabs
def cut.blanks(text: String) -> Cut:
  match text:
    case SNil{}:
      Cut{"", ""}
    case SCon{+h, +t}:
      cut.stop(Bool.not(Bool.or(Char.is_eq(h, ' '), Char.is_eq(h, '\t'))), h, t, cut.blanks(t))

# the character looked for ends what is taken
def cut.last(hit: Bool, ch: Char, tail: String, more: Cut) -> Cut:
  match hit:
    case True{}:
      Cut{SCon{ch, SNil{}}, tail}
    case False{}:
      cut.put(ch, more)

# up to and with the first of a character
def cut.past(text: String, +ch: Char) -> Cut:
  match text:
    case SNil{}:
      Cut{"", ""}
    case SCon{+h, +t}:
      cut.last(Char.is_eq(h, ch), h, t, cut.past(t, ch))

# a value that is not a string: up to a space, a comment or the line's end
def cut.bare(text: String) -> Cut:
  match text:
    case SNil{}:
      Cut{"", ""}
    case SCon{+h, +t}:
      cut.stop(Bool.or(space(h), Char.is_eq(h, '#')), h, t, cut.bare(t))

# what follows an opening quote. ez refuses a value holding a quote or a
# backslash, so the next quote of the same kind closes it.
def cut.quoted(quoted: Bool, +ch: Char, +tail: String) -> Cut:
  match quoted:
    case True{}:
      cut.put(ch, cut.past(tail, ch))
    case False{}:
      cut.bare(SCon{ch, tail})

# a value: a string up to its closing quote, or else a bare word
def cut.value(text: String) -> Cut:
  match text:
    case SNil{}:
      Cut{"", ""}
    case SCon{+h, +t}:
      cut.quoted(Bool.or(Char.is_eq(h, '"'), Char.is_eq(h, '\'')), h, t)

# a pair's line as what comes before its value, the value, and what follows
type Parts is Data:
  Parts{head: String, value: String, trail: String}

# what comes before the value
def Parts.head(parts: Parts) -> String:
  Parts{head, _value, _trail} = parts
  head

# the value
def Parts.value(parts: Parts) -> String:
  Parts{_head, value, _trail} = parts
  value

# what follows it
def Parts.trail(parts: Parts) -> String:
  Parts{_head, _value, trail} = parts
  trail

# the value and what follows it
def pair.value(head: String, cut: Cut) -> Parts:
  Cut{taken, rest} = cut
  Parts{head, taken, rest}

# the spacing after `=`
def pair.space(head: String, cut: Cut) -> Parts:
  Cut{taken, rest} = cut
  pair.value(String.append(head, taken), cut.value(rest))

# the key up to its `=`
def pair.key(cut: Cut) -> Parts:
  Cut{taken, rest} = cut
  pair.space(taken, cut.blanks(rest))

# a pair's line, cut
def pair(text: String) -> Parts:
  pair.key(cut.past(text, '='))

# one line's value in another's place, everything else as it was
def revalue.put(old: Parts, new: Parts) -> String:
  Parts{head, _value, trail} = old
  Parts{_head, value, _trail} = new
  String.append(head, String.append(value, trail))

# the old line with the new line's value
def revalue(old: String, new: String) -> String:
  revalue.put(pair(old), pair(new))

# what a cut left
def Cut.rest(cut: Cut) -> String:
  Cut{_taken, rest} = cut
  rest

# a header with another's table: the indent and what follows the `]` stay
def rehead.put(indent: Cut, name: Cut) -> String:
  Cut{space, rest} = indent
  Cut{table, _after} = name
  String.append(space, String.append(table, Cut.rest(cut.past(rest, ']'))))

# the old header naming the new table
def rehead(old: String, new: String) -> String:
  rehead.put(cut.blanks(old), cut.past(new, ']'))

# ---------------------------------------------------------------------------
# one section's keys changed

# a text in the file's line endings
def ended(eol: String, text: String) -> String:
  String.join(String.lines(text), eol)

# a key's statement, when the section has one of the name
def key.at(hit: Bool, text: String, rest: Maybe<&2, String>) -> Maybe<&2, String>:
  match hit:
    case True{}:
      Some{text}
    case False{}:
      rest

# the statement of the key of this name
def key.find(ks: List<&2, Entry>, +name: String) -> Maybe<&2, String>:
  match ks:
    case []:
      None{}
    case Entry{_above, _note, n, text} <> tl:
      key.at(String.eq(n, name), text, key.find(tl, name))

# whether a key is among these
def key.has(found: Maybe<&2, String>) -> Bool:
  match found:
    case None{}:
      False{}
    case Some{_text}:
      True{}

# whether the old rendering had another statement, or none
def key.differs(was: Maybe<&2, String>, text: String) -> Bool:
  match was:
    case None{}:
      True{}
    case Some{old}:
      Bool.not(String.eq(old, text))

# whether a key of the new ledger is one to add: the file has none, and it is
# not what the old ledger already meant
def key.fresh(has: Bool, was: Maybe<&2, String>, text: String) -> Bool:
  match has:
    case True{}:
      False{}
    case False{}:
      key.differs(was, text)

# one new key in front of the rest
def news.put(add: Bool, key: Entry, rest: List<&2, Entry>) -> List<&2, Entry>:
  match add:
    case True{}:
      key <> rest
    case False{}:
      rest

# the keys the new ledger adds to a section
def news(want: List<&2, Entry>, +old: List<&2, Entry>, +was: List<&2, Entry>, +eol: String) -> List<&2, Entry>:
  match want:
    case []:
      []
    case Entry{_above, _note, +n, +text} <> tl:
      news.put(key.fresh(key.has(key.find(old, n)), key.find(was, n), text), Entry{"", "", n, ended(eol, text)},
        news(tl, old, was, eol))

# whether a text leaves its line unfinished
def open(+text: String) -> Bool:
  Bool.and(Bool.not(String.is_empty(text)), Bool.not(String.ends_with(text, "\n")))

# a line break above the first of these keys
def news.broke(eol: String, ks: List<&2, Entry>) -> List<&2, Entry>:
  match ks:
    case []:
      []
    case Entry{_above, note, name, text} <> tl:
      Entry{eol, note, name, text} <> tl

# the first key to be added starts a line of its own
def news.after(unended: Bool, eol: String, ks: List<&2, Entry>) -> List<&2, Entry>:
  match unended:
    case False{}:
      ks
    case True{}:
      news.broke(eol, ks)

# what becomes of one key of the file
type Fate is Data:
  Stays{}
  Goes{}
  Changes{line: String}

# a key the two renderings agree on stays
def fate.same(same: Bool, now: String) -> Fate:
  match same:
    case True{}:
      Stays{}
    case False{}:
      Changes{now}

# by what the new ledger has for a key the old one had
def fate.new(want: Maybe<&2, String>, +was: String) -> Fate:
  match want:
    case None{}:
      Goes{}
    case Some{+now}:
      fate.same(String.eq(was, now), now)

# a key the old rendering leaves out, as one at its default is, takes the new
# rendering's value; one neither has is one ez does not write, and stays
def fate.unwritten(want: Maybe<&2, String>) -> Fate:
  match want:
    case None{}:
      Stays{}
    case Some{now}:
      Changes{now}

# what becomes of a key of the file, by what the two renderings have of it
def fate(was: Maybe<&2, String>, want: Maybe<&2, String>) -> Fate:
  match was:
    case None{}:
      fate.unwritten(want)
    case Some{old}:
      fate.new(want, old)

# one key of the file as its fate has it: a key that goes takes the comments
# directly above it, leaving what stood alone
def key.put(fate: Fate, key: Entry) -> Entry:
  match fate:
    case Stays{}:
      key
    case Goes{}:
      Entry{above, _note, _name, _text} = key
      Entry{above, "", "", ""}
    case Changes{line}:
      Entry{above, note, name, text} = key
      Entry{above, note, name, revalue(text, line)}

# whether a fate takes a key away
def fate.goes(fate: Fate) -> Bool:
  match fate:
    case Goes{}:
      True{}
    case Stays{}:
      False{}
    case Changes{_line}:
      False{}

# the added keys, here or further on
def walk.add(here: Bool, adds: List<&2, Entry>, rest: List<&2, Entry>) -> List<&2, Entry>:
  match here:
    case True{}:
      List.append(&2, Entry, adds, rest)
    case False{}:
      rest

# the fate of a key of the file
def key.fate(key: Entry, +was: List<&2, Entry>, +want: List<&2, Entry>) -> Fate:
  Entry{_above, _note, +n, _text} = key
  fate(key.find(was, n), key.find(want, n))

# a section's keys changed. The new keys stand where the first key that goes
# stood, or after the last one. `placed` says they have their place.
def walk(
  ks: List<&2, Entry>,
  +was: List<&2, Entry>,
  +want: List<&2, Entry>,
  +adds: List<&2, Entry>,
  +placed: Bool
) -> List<&2, Entry>:
  match ks:
    case []:
      walk.add(Bool.not(placed), adds, [])
    case +hd <> tl:
      +f = key.fate(hd, was, want)
      +here = Bool.and(fate.goes(f), Bool.not(placed))
      key.put(f, hd) <> walk.add(here, adds, walk(tl, was, want, adds, Bool.or(placed, fate.goes(f))))

# the last text of a section, as it stands
def keys.last(ks: List<&2, Entry>, +found: String) -> String:
  match ks:
    case []:
      found
    case Entry{_above, _note, _name, text} <> tl:
      keys.last(tl, text)

# a section changed where the old rendering of it and the new one differ
def sect.edit(sect: Block, was: Block, want: Block, +eol: String) -> Block:
  Block{gap, lead, name, +head, +keys} = sect
  Block{_g0, _l0, _n0, _h0, +ks0} = was
  Block{_g1, _l1, _n1, _h1, +ks1} = want
  +adds = news.after(open(keys.last(keys, head)), eol, news(ks1, keys, ks0, eol))
  Block{gap, lead, name, head, walk(keys, ks0, ks1, adds, False{})}

# ---------------------------------------------------------------------------
# the sections of a file changed

# the section when its name matches, otherwise the rest's
def sect.at(hit: Bool, sect: Block, rest: Maybe<&2, Block>) -> Maybe<&2, Block>:
  match hit:
    case True{}:
      Some{sect}
    case False{}:
      rest

# the section of this name. What has no name is found by none.
def sect.find(ss: List<&2, Block>, +name: String) -> Maybe<&2, Block>:
  match ss:
    case []:
      None{}
    case +hd <> tl:
      sect.at(Bool.and(Bool.not(String.is_empty(name)), String.eq(sect.name(hd), name)), hd,
        sect.find(tl, name))

# whether a section is among these
def sect.has(found: Maybe<&2, Block>) -> Bool:
  match found:
    case None{}:
      False{}
    case Some{_sect}:
      True{}

# what kind of section a name is, in the order ez writes them: 0 for one ez
# does not write
def rank(+name: String) -> U32:
  Bool.pick(U32, String.eq(name, "package"), 1,
  Bool.pick(U32, String.eq(name, "deps"), 2,
  Bool.pick(U32, String.starts_with(name, "deps."), 3,
  Bool.pick(U32, String.eq(name, "tools"), 4,
  Bool.pick(U32, String.starts_with(name, "tools."), 5,
  Bool.pick(U32, String.eq(name, "workspace"), 6,
  Bool.pick(U32, String.eq(name, "workspace.deps"), 7,
  Bool.pick(U32, String.starts_with(name, "workspace.deps."), 8, 0))))))))

# whether a section of a rank is one of several, each named
def rank.listed(+rank: U32) -> Bool:
  Bool.or(U32.is_eq(rank, 3), Bool.or(U32.is_eq(rank, 5), U32.is_eq(rank, 8)))

# whether a section of the new ledger is the old one renamed: the old has no
# section of its name, it is of the kind, and it says the same
def renamed.is(new: Block, +was: List<&2, Block>, +gone: Block) -> Bool:
  Block{_gap, _lead, +n, _head, keys} = new
  Bool.and(Bool.not(sect.has(sect.find(was, n))),
    Bool.and(U32.is_eq(rank(n), rank(sect.name(gone))),
      Bool.and(rank.listed(rank(n)), String.eq(keys.text(keys), keys.text(sect.keys(gone))))))

# the first section a gone one was renamed to
def renamed(want: List<&2, Block>, +was: List<&2, Block>, +gone: Block) -> Maybe<&2, Block>:
  match want:
    case []:
      None{}
    case +hd <> tl:
      sect.at(renamed.is(hd, was, gone), hd, renamed(tl, was, gone))

# what stands alone above a section that goes: a comment stays, blank lines
# go with the section
def gap.left(+gap: String) -> String:
  Bool.pick(String, String.contains(gap, "#"), gap, "")

# a section of the old ledger that the new one has none of: renamed, or gone
def sect.gone(sect: Block, to: Maybe<&2, Block>) -> Block:
  Block{gap, lead, _name, head, keys} = sect
  match to:
    case Some{new}:
      Block{_g, _l, n, h, _k} = new
      Block{gap, lead, n, rehead(head, h), keys}
    case None{}:
      Block{gap.left(gap), "", "", "", []}

# whether the two renderings say the same of a section
def sect.same(was: Block, want: Block) -> Bool:
  String.eq(keys.text(sect.keys(was)), keys.text(sect.keys(want)))

# a section both renderings have: as it was when they agree on it
def sect.kept(same: Bool, sect: Block, was: Block, want: Block, eol: String) -> Block:
  match same:
    case True{}:
      sect
    case False{}:
      sect.edit(sect, was, want, eol)

# by what the new ledger has for a section the old one had
def sect.new(
  now: Maybe<&2, Block>,
  +sect: Block,
  +was: Block,
  +wases: List<&2, Block>,
  +wants: List<&2, Block>,
  eol: String
) -> Block:
  match now:
    case Some{+new}:
      sect.kept(sect.same(was, new), sect, was, new, eol)
    case None{}:
      sect.gone(sect, renamed(wants, wases, was))

# by what the old ledger had: a section it had none of is one ez never wrote,
# and stays
def sect.old(
  before: Maybe<&2, Block>,
  now: Maybe<&2, Block>,
  +sect: Block,
  +wases: List<&2, Block>,
  +wants: List<&2, Block>,
  eol: String
) -> Block:
  match before:
    case None{}:
      sect
    case Some{+was}:
      sect.new(now, sect, was, wases, wants, eol)

# every section of the file, changed where it has to be
def patched(ss: List<&2, Block>, +was: List<&2, Block>, +want: List<&2, Block>, +eol: String) -> List<&2, Block>:
  match ss:
    case []:
      []
    case +hd <> tl:
      +n = sect.name(hd)
      sect.old(sect.find(was, n), sect.find(want, n), hd, was, want, eol) <> patched(tl, was, want, eol)

# ---------------------------------------------------------------------------
# the order the new ledger lists its dependencies and tools in. The lock is
# written in that order, so the file takes it: a section moves whole, and
# what stands alone stays where it stood.

# this place when the name matched
def place.pick(hit: Bool, at: U32, rest: U32) -> U32:
  match hit:
    case True{}:
      at
    case False{}:
      rest

# where a name stands in the new ledger's sections
def place(ss: List<&2, Block>, +name: String, +at: U32) -> U32:
  match ss:
    case []:
      at
    case hd <> tl:
      place.pick(String.eq(sect.name(hd), name), at, place(tl, name, U32.add(at, 1)))

# whether the new ledger lists one section ahead of another of its kind
def ahead(one: Block, other: Block, +want: List<&2, Block>) -> Bool:
  +a = sect.name(one)
  +b = sect.name(other)
  Bool.and(Bool.and(rank.listed(rank(a)), U32.is_eq(rank(a), rank(b))),
    U32.is_lt(place(want, a, 0), place(want, b, 0)))

# sections with one more put in its place, and whether any of them goes ahead
# of it
type Placed is Data:
  Placed{ahead: Bool, sects: List<&2, Block>}

# behind the first when something from there on goes ahead, otherwise in front
def order.put(
  behind: Bool,
  sect: Block,
  first: Block,
  tail: List<&2, Block>,
  further: List<&2, Block>
) -> List<&2, Block>:
  match behind:
    case True{}:
      first <> further
    case False{}:
      sect <> (first <> tail)

# one more section in front of those the rest was put among
def order.step(ahead: Bool, sect: Block, first: Block, tail: List<&2, Block>, more: Placed) -> Placed:
  Placed{found, further} = more
  +behind = Bool.or(ahead, found)
  Placed{behind, order.put(behind, sect, first, tail, further)}

# one section put in its place among others already in theirs
def order.ins(+sect: Block, ss: List<&2, Block>, +want: List<&2, Block>) -> Placed:
  match ss:
    case []:
      Placed{False{}, [sect]}
    case +hd <> +tl:
      order.step(ahead(hd, sect, want), sect, hd, tl, order.ins(sect, tl, want))

# the sections of it
def Placed.sects(placed: Placed) -> List<&2, Block>:
  Placed{_ahead, sects} = placed
  sects

# every section in the new ledger's order
def order(ss: List<&2, Block>, +want: List<&2, Block>) -> List<&2, Block>:
  match ss:
    case []:
      []
    case hd <> tl:
      Placed.sects(order.ins(hd, order(tl, want), want))

# what stands alone above each section
def gaps(ss: List<&2, Block>) -> List<&2, String>:
  match ss:
    case []:
      []
    case hd <> tl:
      sect.gap(hd) <> gaps(tl)

# a section with something else above it
def regap.one(sect: Block, gap: String) -> Block:
  Block{_gap, lead, name, head, keys} = sect
  Block{gap, lead, name, head, keys}

# the sections with these above them, in this order
def regap(ss: List<&2, Block>, gs: List<&2, String>) -> List<&2, Block>:
  match ss:
    case []:
      []
    case hd <> tl:
      match gs:
        case []:
          hd <> tl
        case g <> more:
          regap.one(hd, g) <> regap(tl, more)

# ---------------------------------------------------------------------------
# the sections the new ledger adds

# whether what the old rendering had of a section, gone from the new one,
# became this one
def taken.one(old: Maybe<&2, Block>, +gone: Bool, +was: List<&2, Block>, +new: Block) -> Bool:
  match old:
    case None{}:
      False{}
    case Some{sect}:
      Bool.and(gone, renamed.is(new, was, sect))

# whether any section the new ledger dropped was renamed to this one
def taken(olds: List<&2, Block>, +was: List<&2, Block>, +wants: List<&2, Block>, +new: Block) -> Bool:
  match olds:
    case []:
      False{}
    case +hd <> tl:
      Bool.or(
        taken.one(sect.find(was, sect.name(hd)), Bool.not(sect.has(sect.find(wants, sect.name(hd)))), was, new),
        taken(tl, was, wants, new))

# whether a section of the new ledger is one to add
def adds.is(+new: Block, +ss: List<&2, Block>, +was: List<&2, Block>, +wants: List<&2, Block>) -> Bool:
  +n = sect.name(new)
  Bool.and(Bool.not(sect.has(sect.find(ss, n))),
    Bool.and(Bool.not(sect.has(sect.find(was, n))), Bool.not(taken(ss, was, wants, new))))

# every key in the file's line endings
def keys.ended(ks: List<&2, Entry>, +eol: String) -> List<&2, Entry>:
  match ks:
    case []:
      []
    case Entry{_above, _note, name, text} <> tl:
      Entry{"", "", name, ended(eol, text)} <> keys.ended(tl, eol)

# a section of the new ledger as it goes into this file
def adds.as(sect: Block, gap: String, +eol: String) -> Block:
  Block{_gap, _lead, name, head, keys} = sect
  Block{gap, "", name, ended(eol, head), keys.ended(keys, eol)}

# whether a section ranks no higher than this
def under(sect: Block, +at: U32) -> Bool:
  +r = rank(sect.name(sect))
  Bool.and(U32.is_ne(r, 0), U32.is_ge(at, r))

# whether any of these does
def any.under(ss: List<&2, Block>, +at: U32) -> Bool:
  match ss:
    case []:
      False{}
    case hd <> tl:
      Bool.or(under(hd, at), any.under(tl, at))

# whether a section ranks higher than this
def over(sect: Block, +at: U32) -> Bool:
  U32.is_lt(at, rank(sect.name(sect)))

# further on, or here: in front of a section of a later kind, else behind
def add.put(
  further: Bool,
  before: Bool,
  new: Block,
  first: Block,
  tail: List<&2, Block>,
  rest: List<&2, Block>
) -> List<&2, Block>:
  match further:
    case True{}:
      first <> rest
    case False{}:
      match before:
        case True{}:
          new <> (first <> tail)
        case False{}:
          first <> (new <> tail)

# a section added after the last of its kind or an earlier one
def add.ins(+new: Block, ss: List<&2, Block>, +at: U32) -> List<&2, Block>:
  match ss:
    case []:
      [new]
    case +hd <> +tl:
      add.put(any.under(tl, at), over(hd, at), new, hd, tl, add.ins(new, tl, at))

# one section of the new ledger, added when it is one to add
def adds.one(add: Bool, +new: Block, ss: List<&2, Block>, gap: String, eol: String) -> List<&2, Block>:
  match add:
    case True{}:
      add.ins(adds.as(new, gap, eol), ss, rank(sect.name(new)))
    case False{}:
      ss

# some section has something above it
def apart.pick(none: Bool, eol: String, rest: String) -> String:
  match none:
    case True{}:
      rest
    case False{}:
      eol

# the blank line this file sets between sections, "" when it sets none
def apart(ss: List<&2, Block>, +eol: String) -> String:
  match ss:
    case []:
      ""
    case hd <> tl:
      apart.pick(String.is_empty(sect.gap(hd)), eol, apart(tl, eol))

# every section the new ledger adds, in its order. `olds` is the file as it
# was, which says what is there already.
def added(
  news: List<&2, Block>,
  +olds: List<&2, Block>,
  +was: List<&2, Block>,
  +wants: List<&2, Block>,
  acc: List<&2, Block>,
  +eol: String
) -> List<&2, Block>:
  match news:
    case []:
      acc
    case +hd <> tl:
      added(tl, olds, was, wants,
        adds.one(adds.is(hd, olds, was, wants), hd, acc, apart(olds, eol), eol), eol)

# the sections of the patched file, from the old rendering's and the new one's
def pieces(+olds: List<&2, Block>, +was: List<&2, Block>, +want: List<&2, Block>, +eol: String) -> List<&2, Block>:
  +left = patched(olds, was, want, eol)
  added(want, olds, was, want, regap(order(left, want), gaps(left)), eol)

# ---------------------------------------------------------------------------
# put together

# every section's text, then the file's tail
def texts(ss: List<&2, Block>, tail: String) -> List<&2, String>:
  match ss:
    case []:
      [tail]
    case hd <> tl:
      sect.text(hd) <> texts(tl, tail)

# the line break between a part that leaves its line unfinished and more
def seam(unended: Bool, eol: String) -> String:
  match unended:
    case True{}:
      eol
    case False{}:
      ""

# parts one after another, each starting a line
def glue(parts: List<&2, String>, +eol: String) -> String:
  match parts:
    case []:
      ""
    case +hd <> tl:
      +rest = glue(tl, eol)
      String.append(hd, String.append(seam(Bool.and(open(hd), Bool.not(String.is_empty(rest))), eol), rest))

# the line ending a file's first line has
def eol(+text: String) -> String:
  Bool.pick(String, String.contains(text, "\r\n"), "\r\n", "\n")

# the old file changed where the two renderings differ
def patch.file(old: Sheet, was: Sheet, want: Sheet, +eol: String) -> String:
  Sheet{olds, tail} = old
  Sheet{ws, _t0} = was
  Sheet{ns, _t1} = want
  glue(texts(pieces(olds, ws, ns, eol), tail), eol)

# the same, of the texts
def patch(+old: String, was: String, want: String) -> String:
  patch.file(split(old), split(was), split(want), eol(old))

# ---------------------------------------------------------------------------
# keeping

# the text to write, and whether the file was written anew, losing what the
# new rendering does not hold
type Kept is Data:
  Kept{text: String, anew: Bool}

# the text to write
def Kept.text(kept: Kept) -> String:
  Kept{text, _anew} = kept
  text

# whether the file was written anew
def Kept.anew(kept: Kept) -> Bool:
  Kept{_text, anew} = kept
  anew

# whether two renderings are one ledger's
def alike(+one: String, +other: String) -> Bool:
  Bool.and(Bool.not(String.is_empty(other)), String.eq(one, other))

# the patched file when it means what the new one does, else the new one
def settle(fits: Bool, patched: String, new: String) -> Kept:
  match fits:
    case True{}:
      Kept{patched, False{}}
    case False{}:
      Kept{new, True{}}

# once it is known whether there is anything to change
def keep.go(same: Bool, +old: String, +new: String, +was: String, +want: String) -> Kept:
  match same:
    case True{}:
      Kept{old, False{}}
    case False{}:
      +made = patch(old, was, want)
      settle(alike(canon(made), want), made, new)

# what to write over `old` for a command that renders `new`
def keep(+old: String, +new: String) -> Kept:
  +was = canon(old)
  +want = canon(new)
  keep.go(alike(was, want), old, new, was, want)
