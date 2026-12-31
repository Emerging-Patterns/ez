# A write to an ez.toml that is there keeps what it has no reason to change.
# ez renders a ledger from its model, which holds no comment, no key ez does
# not write, and no order or spacing a person chose. So the file is not
# replaced by that rendering: the rendering of the old file and the new one
# are compared, and the file is changed only where they differ
# (src/ledger/keep.bend). A section both say the same of, and one neither
# writes, stands byte for byte. In a section that changes, a key both say the
# same of, or neither writes, stands byte for byte, and a key whose value
# changes keeps what is around the value. A comment with a blank line between
# it and what follows stays where it is, as does what stands at the end of the
# file. The result means what the new rendering means. When the file is laid
# out so that this cannot be done, as with a dotted key, the new rendering is
# written and ez says that the comments were lost.
#
# What is proved is `keep`; that the commands call it on every ledger they
# write is lock/run.bend's `exec.plan`, which is IO and trusted
# (src/ez/app.bend). That `canon` of a ledger's text is what ez means by it
# rests on eztoml's round trip, as laws/WrittenLedgerReadsBack.bend does.
import Base
import ../src/ledger/keep.bend as K

# parts one after another. Law vocabulary: ez never calls these.
def concat(ts: List<&2, String>) -> String:
  match ts:
    case []:
      ""
    case hd <> tl:
      String.append(hd, concat(tl))

# the sections of a file, one after another, then what follows
def blocks.text(ss: List<&2, K.Block>, tail: String) -> String:
  match ss:
    case []:
      tail
    case hd <> tl:
      String.append(K.sect.text(hd), blocks.text(tl, tail))

# a file's text
def sheet.text(sheet: K.Sheet) -> String:
  K.Sheet{sects, tail} = sheet
  blocks.text(sects, tail)

# whether one of these sections has this text below what stands alone above it
def holds(ss: List<&2, K.Block>, +text: String) -> Bool:
  match ss:
    case []:
      False{}
    case hd <> tl:
      rest = holds(tl, text)
      Bool.or(String.eq(K.body(hd), text), rest)

# whether one of these sections has this standing alone above it
def holds.gap(ss: List<&2, K.Block>, +gap: String) -> Bool:
  match ss:
    case []:
      False{}
    case hd <> tl:
      rest = holds.gap(tl, gap)
      Bool.or(String.eq(K.sect.gap(hd), gap), rest)

# whether one of these keys stands as this text
def holds.key(ks: List<&2, K.Entry>, +text: String) -> Bool:
  match ks:
    case []:
      False{}
    case hd <> tl:
      rest = holds.key(tl, text)
      Bool.or(String.eq(K.key.text(hd), text), rest)

# whether the two renderings give ez no reason to change a section, by what
# each has of it: the old has none, so ez never wrote it, or both have it and
# say the same
def unchanged.of(before: Maybe<&2, K.Block>, now: Maybe<&2, K.Block>) -> Bool:
  match before:
    case None{}:
      True{}
    case Some{was}:
      match now:
        case None{}:
          False{}
        case Some{want}:
          K.sect.same(was, want)

# the same of a section of the file
def unchanged(+sect: K.Block, was: List<&2, K.Block>, want: List<&2, K.Block>) -> Bool:
  unchanged.of(K.sect.find(was, K.sect.name(sect)), K.sect.find(want, K.sect.name(sect)))

# what stands before a part, once parts are put together: each part ahead of
# it, with a line break after the ones that leave a line unfinished
def before(parts: List<&2, String>, +after: List<&2, String>, +eol: String) -> String:
  match parts:
    case []:
      ""
    case +hd <> +tl:
      String.append(hd, String.append(
        K.seam(Bool.and(K.open(hd), Bool.not(String.is_empty(K.glue(List.append(&2, String, tl, after), eol)))), eol),
        before(tl, after, eol)))

# LAW: what a write leaves means what the new rendering means, whatever the
# file held
law written_means_the_new:
  for +old: String
  for +new: String
  {K.canon(K.Kept.text(K.keep(old, new))) == K.canon(new) : String}

# LAW: a ledger that means what it meant is left byte for byte
law same_meaning_untouched:
  for +old: String
  for +new: String
  for +same: {K.canon(old) == K.canon(new) : String}
  for +some: {String.is_empty(K.canon(new)) == False{} : Bool}
  {K.keep(old, new) == K.Kept{old, False{}} : K.Kept}

# LAW: when the file is written anew, and ez says so, it is the new rendering
law anew_is_the_new:
  for +old: String
  for +new: String
  for +anew: {K.Kept.anew(K.keep(old, new)) == True{} : Bool}
  {K.Kept.text(K.keep(old, new)) == new : String}

# LAW: reading a file into its sections loses nothing: put together again
# they are the file, byte for byte
law split_loses_nothing:
  for +text: String
  {sheet.text(K.split(text)) == text : String}

# LAW: every section the two renderings give no reason to change is among the
# sections written, with its header, its comments and its keys byte for byte,
# whatever the file, and wherever in it the section stands
law unchanged_section_stands:
  for +ahead: List<&2, K.Block>
  for +sect: K.Block
  for +behind: List<&2, K.Block>
  for +was: List<&2, K.Block>
  for +want: List<&2, K.Block>
  for +eol: String
  for +same: {unchanged(sect, was, want) == True{} : Bool}
  {holds(K.pieces(List.append(&2, K.Block, ahead, sect <> behind), was, want, eol), K.body(sect))
    == True{} : Bool}

# LAW: and so does every comment that stands alone above a section, whatever
# becomes of the section
law lone_comment_stays:
  for +ahead: List<&2, K.Block>
  for +sect: K.Block
  for +behind: List<&2, K.Block>
  for +was: List<&2, K.Block>
  for +want: List<&2, K.Block>
  for +eol: String
  for +said: {String.contains(K.sect.gap(sect), "#") == True{} : Bool}
  {holds.gap(K.pieces(List.append(&2, K.Block, ahead, sect <> behind), was, want, eol), K.sect.gap(sect))
    == True{} : Bool}

# LAW: what is written is those sections and the file's tail, each part
# starting a line
law patch_writes_the_pieces:
  for +old: K.Sheet
  for +was: K.Sheet
  for +want: K.Sheet
  for +eol: String
  {K.patch.file(old, was, want, eol)
    == K.glue(K.texts(K.pieces(K.Sheet.sects(old), K.Sheet.sects(was), K.Sheet.sects(want), eol),
      K.Sheet.tail(old)), eol) : String}

# LAW: and a file that is changed, not written anew, is that: the old file's
# sections, patched by the two renderings
law kept_is_the_patch:
  for +old: String
  for +new: String
  for +differs: {K.alike(K.canon(old), K.canon(new)) == False{} : Bool}
  for +held: {K.Kept.anew(K.keep(old, new)) == False{} : Bool}
  {K.Kept.text(K.keep(old, new))
    == K.patch.file(K.split(old), K.split(K.canon(old)), K.split(K.canon(new)), K.eol(old)) : String}

# LAW: and each part put together stands in the result whole, with nothing
# changed in it
law part_stands:
  for +ahead: List<&2, String>
  for +part: String
  for +behind: List<&2, String>
  for +eol: String
  {K.glue(List.append(&2, String, ahead, part <> behind), eol)
    == String.append(before(ahead, part <> behind, eol), K.glue(part <> behind, eol)) : String}

# LAW: a part starts what follows it
law part_leads:
  for +part: String
  for +behind: List<&2, String>
  for +eol: String
  {K.glue(part <> behind, eol)
    == String.append(part, String.append(
      K.seam(Bool.and(K.open(part), Bool.not(String.is_empty(K.glue(behind, eol)))), eol),
      K.glue(behind, eol))) : String}

# LAW: in a section that changes, a key the two renderings give no reason to
# change, one ez does not write among them, stands byte for byte, with the
# comments above it
law unchanged_key_stands:
  for +ahead: List<&2, K.Entry>
  for +key: K.Entry
  for +behind: List<&2, K.Entry>
  for +was: List<&2, K.Entry>
  for +want: List<&2, K.Entry>
  for +adds: List<&2, K.Entry>
  for +placed: Bool
  for +stays: {K.key.fate(key, was, want) == K.Stays{} : K.Fate}
  {holds.key(K.walk(List.append(&2, K.Entry, ahead, key <> behind), was, want, adds, placed), K.key.text(key))
    == True{} : Bool}

# LAW: a key that neither rendering writes stays, whatever its section does
law unknown_key_stays:
  for +above: String
  for +note: String
  for +name: String
  for +text: String
  for +was: List<&2, K.Entry>
  for +want: List<&2, K.Entry>
  for +before: {K.key.find(was, name) == None{} : Maybe<&2, String>}
  for +after: {K.key.find(want, name) == None{} : Maybe<&2, String>}
  {K.key.fate(K.Entry{above, note, name, text}, was, want) == K.Stays{} : K.Fate}

# LAW: a key of the file that only the new rendering writes, as one that spelled
# out a default does when its value moves, takes the new value
law default_takes_new_value:
  for +line: String
  {K.fate(None{}, Some{line}) == K.Changes{line} : K.Fate}

# LAW: and one both write the same stays
law same_key_stays:
  for +line: String
  {K.fate(Some{line}, Some{line}) == K.Stays{} : K.Fate}

# LAW: a section that changes keeps its header and the comments above it
law edited_section_keeps_header:
  for +sect: K.Block
  for +was: K.Block
  for +want: K.Block
  for +eol: String
  {K.sect.head(K.sect.edit(sect, was, want, eol)) == K.sect.head(sect) : String}

# LAW: a line cut into what is before its value, the value and what follows is
# the line
law line_cut_loses_nothing:
  for +line: String
  {String.append(K.Parts.head(K.pair(line)), String.append(K.Parts.value(K.pair(line)), K.Parts.trail(K.pair(line))))
    == line : String}

# LAW: a key whose value changes gets the new value, and nothing else on its
# line changes
law value_alone_changes:
  for +old: String
  for +new: String
  {K.revalue(old, new)
    == String.append(K.Parts.head(K.pair(old)), String.append(K.Parts.value(K.pair(new)), K.Parts.trail(K.pair(old))))
    : String}
