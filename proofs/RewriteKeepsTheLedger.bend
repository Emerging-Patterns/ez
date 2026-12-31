# Proofs for laws/RewriteKeepsTheLedger.bend.
import Base
import ../src/check/eq.bend as Eq
import ../src/check/str.bend as Str
import ../src/ledger/keep.bend as K
import ../laws/RewriteKeepsTheLedger.bend as Laws

# ---------------------------------------------------------------------------
# what `keep` answers

# the two parts of a True `alike` make the renderings one
def alike.eq(+one: String, +other: String, +e: {K.alike(one, other) == True{} : Bool}) -> {one == other : String}:
  Str.string_eq_true(one, other, Eq.and.right(Bool.not(String.is_empty(other)), String.eq(one, other), e))

# a patched file is kept only when it means what the new one does
def settle_means(
  fits: Bool,
  +made: String,
  +new: String,
  +ev: {K.alike(K.canon(made), K.canon(new)) == fits : Bool}
) -> {K.canon(K.Kept.text(K.settle(fits, made, new))) == K.canon(new) : String}:
  match fits:
    case True{}:
      alike.eq(K.canon(made), K.canon(new), ev)
    case False{}:
      {==}

# the same, of the whole choice
def go_means(
  same: Bool,
  +old: String,
  +new: String,
  +ev: {K.alike(K.canon(old), K.canon(new)) == same : Bool}
) -> {K.canon(K.Kept.text(K.keep.go(same, old, new, K.canon(old), K.canon(new)))) == K.canon(new) : String}:
  match same:
    case True{}:
      alike.eq(K.canon(old), K.canon(new), ev)
    case False{}:
      settle_means(K.alike(K.canon(K.patch(old, K.canon(old), K.canon(new))), K.canon(new)),
        K.patch(old, K.canon(old), K.canon(new)), new, {==})

def Laws.written_means_the_new(old, new):
  go_means(K.alike(K.canon(old), K.canon(new)), old, new, {==})

def Laws.same_meaning_untouched(old, new, same, some):
  %Equal.sym(String, K.canon(old), K.canon(new), same)
    : {K.keep.go(K.alike(_, K.canon(new)), old, new, _, K.canon(new)) == K.Kept{old, False{}} : K.Kept}
  %Equal.sym(Bool, String.is_empty(K.canon(new)), False{}, some)
    : {K.keep.go(Bool.and(Bool.not(_), String.eq(K.canon(new), K.canon(new))), old, new, K.canon(new), K.canon(new))
      == K.Kept{old, False{}} : K.Kept}
  %Equal.sym(Bool, String.eq(K.canon(new), K.canon(new)), True{}, Eq.string_eq_self(K.canon(new)))
    : {K.keep.go(_, old, new, K.canon(new), K.canon(new)) == K.Kept{old, False{}} : K.Kept}
  {==}

# the way out writes the new rendering
def settle_anew(
  fits: Bool,
  +made: String,
  +new: String,
  +anew: {K.Kept.anew(K.settle(fits, made, new)) == True{} : Bool}
) -> {K.Kept.text(K.settle(fits, made, new)) == new : String}:
  match fits:
    case True{}:
      Eq.bit.absurd(&2, {made == new : String}, anew)
    case False{}:
      {==}

# the same, of the whole choice
def go_anew(
  same: Bool,
  +old: String,
  +new: String,
  +was: String,
  +want: String,
  +anew: {K.Kept.anew(K.keep.go(same, old, new, was, want)) == True{} : Bool}
) -> {K.Kept.text(K.keep.go(same, old, new, was, want)) == new : String}:
  match same:
    case True{}:
      Eq.bit.absurd(&2, {old == new : String}, anew)
    case False{}:
      settle_anew(K.alike(K.canon(K.patch(old, was, want)), want), K.patch(old, was, want), new, anew)

def Laws.anew_is_the_new(old, new, anew):
  go_anew(K.alike(K.canon(old), K.canon(new)), old, new, K.canon(old), K.canon(new), anew)

# a file not written anew is the patched one
def settle_held(
  fits: Bool,
  +made: String,
  +new: String,
  +held: {K.Kept.anew(K.settle(fits, made, new)) == False{} : Bool}
) -> {K.Kept.text(K.settle(fits, made, new)) == made : String}:
  match fits:
    case True{}:
      {==}
    case False{}:
      Eq.bit.absurd2(&2, {new == made : String}, held)

def Laws.kept_is_the_patch(old, new, differs, held):
  +was = K.canon(old)
  +want = K.canon(new)
  +made = K.patch(old, was, want)
  %Equal.sym(Bool, K.alike(was, want), False{}, differs)
    : {K.Kept.text(K.keep.go(_, old, new, was, want)) == made : String}
  settle_held(K.alike(K.canon(made), want), made, new,
    Equal.trans(Bool, K.Kept.anew(K.settle(K.alike(K.canon(made), want), made, new)), K.Kept.anew(K.keep(old, new)),
      False{},
      Equal.cong(Bool, Bool, x => K.Kept.anew(K.keep.go(x, old, new, was, want)), False{}, K.alike(was, want),
        Equal.sym(Bool, K.alike(was, want), False{}, differs)),
      held))

# ---------------------------------------------------------------------------
# reading loses nothing

# a character in front of the first line is in front of the whole
def put_concat(
  ends: Bool,
  +ch: Char,
  +rest: List<&2, String>
) -> {Laws.concat(K.lines.put(ends, ch, rest)) == SCon{ch, Laws.concat(rest)} : String}:
  match ends:
    case True{}:
      {==}
    case False{}:
      match rest:
        case []:
          {==}
        case hd <> tl:
          {==}

# a text's lines are the text
def lines_concat(text: String) -> {Laws.concat(K.lines(text)) == text : String}:
  match text:
    case SNil{}:
      {==}
    case SCon{+h, +t}:
      Equal.trans(String, Laws.concat(K.lines(SCon{h, t})), SCon{h, Laws.concat(K.lines(t))}, SCon{h, t},
        put_concat(Char.is_eq(h, '\n'), h, K.lines(t)),
        Equal.cong(String, String, x => SCon{h, x}, Laws.concat(K.lines(t)), t, lines_concat(t)))

# an empty text appended to nothing is nothing
def nothing(acc: String, +ev: {String.is_empty(acc) == True{} : Bool}) -> {"" == String.append(acc, "") : String}:
  match acc:
    case SNil{}:
      {==}
    case SCon{h, t}:
      Eq.bit.absurd(&2, {"" == String.append(SCon{h, t}, "") : String}, ev)

# what is left gathered at the end is the last statement
def last_concat(
  empty: Bool,
  +acc: String,
  +ev: {String.is_empty(acc) == empty : Bool}
) -> {Laws.concat(Bool.pick(List<&2, String>, empty, [], [acc])) == String.append(acc, "") : String}:
  match empty:
    case True{}:
      nothing(acc, ev)
    case False{}:
      {==}

# that statements gathered are the text they were gathered from
def Gathered(ls: List<&2, String>, +acc: String) -> Data:
  {Laws.concat(K.stmts(ls, acc)) == String.append(acc, Laws.concat(ls)) : String}

# one step, once it is known whether the run is whole
def step_concat(
  ok: Bool,
  +run: String,
  +tl: List<&2, String>,
  +ih: Gathered(tl, Bool.pick(String, ok, "", run))
) -> {Laws.concat(K.stmts.put(ok, run, K.stmts(tl, Bool.pick(String, ok, "", run))))
  == String.append(run, Laws.concat(tl)) : String}:
  match ok:
    case True{}:
      Equal.cong(String, String, x => String.append(run, x), Laws.concat(K.stmts(tl, "")), Laws.concat(tl), ih)
    case False{}:
      ih

# a statement is put in front, or else still being gathered
def stmts_concat(
  ls: List<&2, String>,
  +acc: String
) -> {Laws.concat(K.stmts(ls, acc)) == String.append(acc, Laws.concat(ls)) : String}:
  match ls:
    case []:
      last_concat(String.is_empty(acc), acc, {==})
    case +hd <> +tl:
      Equal.trans(String, Laws.concat(K.stmts(hd <> tl, acc)),
        String.append(String.append(acc, hd), Laws.concat(tl)),
        String.append(acc, String.append(hd, Laws.concat(tl))),
        step_concat(K.whole(String.append(acc, hd)), String.append(acc, hd), tl,
          stmts_concat(tl, Bool.pick(String, K.whole(String.append(acc, hd)), "", String.append(acc, hd)))),
        Eq.append_assoc(acc, hd, Laws.concat(tl)))

# the text of what a run of statements was read as
def scan.text(scan: K.Scan) -> String:
  match scan:
    case K.Scan{keys, sects, tail}:
      String.append(K.keys.text(keys), Laws.blocks.text(sects, tail))

# two brackets moved at once
def three(
  +a: String,
  +b: String,
  +c: String,
  +d: String
) -> {String.append(String.append(a, String.append(b, c)), d)
  == String.append(a, String.append(b, String.append(c, d))) : String}:
  Equal.trans(String, String.append(String.append(a, String.append(b, c)), d),
    String.append(a, String.append(String.append(b, c), d)),
    String.append(a, String.append(b, String.append(c, d))),
    Eq.append_assoc(a, String.append(b, c), d),
    Equal.cong(String, String, x => String.append(a, x), String.append(String.append(b, c), d),
      String.append(b, String.append(c, d)), Eq.append_assoc(b, c, d)))

# the same with four parts and what follows them
def four(
  +a: String,
  +b: String,
  +c: String,
  +d: String,
  +e: String
) -> {String.append(String.append(a, String.append(b, String.append(c, d))), e)
  == String.append(a, String.append(b, String.append(c, String.append(d, e)))) : String}:
  Equal.trans(String, String.append(String.append(a, String.append(b, String.append(c, d))), e),
    String.append(a, String.append(b, String.append(String.append(c, d), e))),
    String.append(a, String.append(b, String.append(c, String.append(d, e)))),
    three(a, b, String.append(c, d), e),
    Equal.cong(String, String, x => String.append(a, String.append(b, x)), String.append(String.append(c, d), e),
      String.append(c, String.append(d, e)), Eq.append_assoc(c, d, e)))

# a header's section has the header and what follows it, after what stands
# above and its comments
def open_text(
  seen: Bool,
  +above: String,
  +note: String,
  +name: String,
  +head: String,
  +keys: List<&2, K.Entry>,
  +more: String
) -> {String.append(K.sect.text(K.sect.open(seen, above, note, name, head, keys)), more)
  == String.append(above, String.append(note, String.append(head, String.append(K.keys.text(keys), more)))) : String}:
  match seen:
    case True{}:
      four(above, note, head, K.keys.text(keys), more)
    case False{}:
      +run : String = String.append(head, K.keys.text(keys))
      +most : String = String.append(head, String.append(K.keys.text(keys), more))
      Equal.trans(String, String.append(String.append(String.append(above, note), run), more),
        String.append(String.append(above, note), String.append(run, more)),
        String.append(above, String.append(note, most)),
        Eq.append_assoc(String.append(above, note), run, more),
        Equal.trans(String, String.append(String.append(above, note), String.append(run, more)),
          String.append(String.append(above, note), most), String.append(above, String.append(note, most)),
          Equal.cong(String, String, x => String.append(String.append(above, note), x), String.append(run, more), most,
            Eq.append_assoc(head, K.keys.text(keys), more)),
          Eq.append_assoc(above, note, most)))

# a key is in front of what follows it, after what stands above and its
# comments
def key_text(
  +above: String,
  +note: String,
  +text: String,
  +keys: String,
  +more: String
) -> {String.append(String.append(String.append(above, String.append(note, text)), keys), more)
  == String.append(above, String.append(note, String.append(text, String.append(keys, more)))) : String}:
  +run : String = String.append(above, String.append(note, text))
  +most : String = String.append(keys, more)
  Equal.trans(String, String.append(String.append(run, keys), more), String.append(run, most),
    String.append(above, String.append(note, String.append(text, most))),
    Eq.append_assoc(run, keys, more), three(above, note, text, most))

# that what was read is what stood above, then what follows
def Reads(scan: K.Scan, above: String, note: String, more: String) -> Data:
  {scan.text(scan) == String.append(above, String.append(note, more)) : String}

# one statement read: its text is in front of the rest's, whatever it is
def put_text(
  kind: K.Stmt,
  +hd: String,
  +above: String,
  +note: String,
  +seen: Bool,
  +rest: K.Scan,
  +more: String,
  +er: Reads(rest, K.next.above(kind, above, note, hd), K.next.note(kind, note, hd), more)
) -> {scan.text(K.read.put(kind, hd, above, note, seen, rest))
  == String.append(above, String.append(note, String.append(hd, more))) : String}:
  match kind:
    case K.KBlank{}:
      Equal.trans(String, scan.text(rest), String.append(String.append(above, String.append(note, hd)), more),
        String.append(above, String.append(note, String.append(hd, more))), er,
        three(above, note, hd, more))
    case K.KNote{}:
      Equal.trans(String, scan.text(rest), String.append(above, String.append(String.append(note, hd), more)),
        String.append(above, String.append(note, String.append(hd, more))), er,
        Equal.cong(String, String, x => String.append(above, x), String.append(String.append(note, hd), more),
          String.append(note, String.append(hd, more)), Eq.append_assoc(note, hd, more)))
    case K.KHead{}:
      match rest:
        case K.Scan{+keys, +sects, +tail}:
          Equal.trans(String,
            String.append(K.sect.text(K.sect.open(seen, above, note, K.name(K.KHead{}, hd), hd, keys)),
              Laws.blocks.text(sects, tail)),
            String.append(above, String.append(note, String.append(hd, String.append(K.keys.text(keys),
              Laws.blocks.text(sects, tail))))),
            String.append(above, String.append(note, String.append(hd, more))),
            open_text(seen, above, note, K.name(K.KHead{}, hd), hd, keys, Laws.blocks.text(sects, tail)),
            Equal.cong(String, String, x => String.append(above, String.append(note, String.append(hd, x))),
              String.append(K.keys.text(keys), Laws.blocks.text(sects, tail)), more, er))
    case K.KPair{}:
      match rest:
        case K.Scan{+keys, +sects, +tail}:
          Equal.trans(String,
            String.append(String.append(String.append(above, String.append(note, hd)), K.keys.text(keys)),
              Laws.blocks.text(sects, tail)),
            String.append(above, String.append(note, String.append(hd, String.append(K.keys.text(keys),
              Laws.blocks.text(sects, tail))))),
            String.append(above, String.append(note, String.append(hd, more))),
            key_text(above, note, hd, K.keys.text(keys), Laws.blocks.text(sects, tail)),
            Equal.cong(String, String, x => String.append(above, String.append(note, String.append(hd, x))),
              String.append(K.keys.text(keys), Laws.blocks.text(sects, tail)), more, er))

# statements read are those statements, after what stood over the first
def read_text(
  ss: List<&2, String>,
  +above: String,
  +note: String,
  +seen: Bool
) -> {scan.text(K.read(ss, above, note, seen)) == String.append(above, String.append(note, Laws.concat(ss))) : String}:
  match ss:
    case []:
      Equal.cong(String, String, x => String.append(above, x), note, String.append(note, ""),
        Equal.sym(String, String.append(note, ""), note, Eq.append_nil(note)))
    case +hd <> +tl:
      put_text(K.kind(hd), hd, above, note, seen,
        K.read(tl, K.next.above(K.kind(hd), above, note, hd), K.next.note(K.kind(hd), note, hd),
          K.next.seen(K.kind(hd), seen)),
        Laws.concat(tl),
        read_text(tl, K.next.above(K.kind(hd), above, note, hd), K.next.note(K.kind(hd), note, hd),
          K.next.seen(K.kind(hd), seen)))

# the pairs before the first header stand first
def file_text(scan: K.Scan) -> {Laws.sheet.text(K.file.of(scan)) == scan.text(scan) : String}:
  match scan:
    case K.Scan{keys, sects, tail}:
      match keys:
        case []:
          {==}
        case hd <> tl:
          {==}

def Laws.split_loses_nothing(text):
  Equal.trans(String, Laws.sheet.text(K.split(text)),
    scan.text(K.read(K.stmts(K.lines(text), ""), "", "", False{})), text,
    file_text(K.read(K.stmts(K.lines(text), ""), "", "", False{})),
    Equal.trans(String, scan.text(K.read(K.stmts(K.lines(text), ""), "", "", False{})),
      Laws.concat(K.stmts(K.lines(text), "")), text,
      read_text(K.stmts(K.lines(text), ""), "", "", False{}),
      Equal.trans(String, Laws.concat(K.stmts(K.lines(text), "")), Laws.concat(K.lines(text)), text,
        stmts_concat(K.lines(text), ""), lines_concat(text))))

# ---------------------------------------------------------------------------
# what stays through the patching

# a True on the right makes an `or` True
def or_right(a: Bool, +b: Bool, +eb: {b == True{} : Bool}) -> {Bool.or(a, b) == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      eb

# two asks of an `or` change places
def or_swap(a: Bool, b: Bool, +c: Bool) -> {Bool.or(a, Bool.or(b, c)) == Bool.or(b, Bool.or(a, c)) : Bool}:
  match a b:
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}

# an `or` that stays True when its right side is replaced by one that is True
# whenever it was
def or_keep(
  a: Bool,
  +b: Bool,
  +c: Bool,
  +e: {Bool.or(a, b) == True{} : Bool},
  step: {b == True{} : Bool} -> {c == True{} : Bool}
) -> {Bool.or(a, c) == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      step(e)

# a section the two renderings give no reason to change comes out as it went
# in
def old_same(
  before: Maybe<&2, K.Block>,
  now: Maybe<&2, K.Block>,
  +sect: K.Block,
  +wases: List<&2, K.Block>,
  +wants: List<&2, K.Block>,
  +eol: String,
  +same: {Laws.unchanged.of(before, now) == True{} : Bool}
) -> {K.sect.old(before, now, sect, wases, wants, eol) == sect : K.Block}:
  match before:
    case None{}:
      {==}
    case Some{+was}:
      match now:
        case None{}:
          Eq.bit.absurd(&2, {K.sect.new(None{}, sect, was, wases, wants, eol) == sect : K.Block}, same)
        case Some{+want}:
          %Equal.sym(Bool, K.sect.same(was, want), True{}, same)
            : {K.sect.kept(_, sect, was, want, eol) == sect : K.Block}
          {==}

# a section found in the list is still found after patching the ones ahead
def patched_holds(
  ahead: List<&2, K.Block>,
  +sect: K.Block,
  +behind: List<&2, K.Block>,
  +was: List<&2, K.Block>,
  +want: List<&2, K.Block>,
  +eol: String,
  +same: {Laws.unchanged(sect, was, want) == True{} : Bool}
) -> {Laws.holds(K.patched(List.append(&2, K.Block, ahead, sect <> behind), was, want, eol), K.body(sect))
  == True{} : Bool}:
  match ahead:
    case []:
      %Equal.sym(K.Block,
          K.sect.old(K.sect.find(was, K.sect.name(sect)), K.sect.find(want, K.sect.name(sect)), sect, was, want, eol),
          sect,
          old_same(K.sect.find(was, K.sect.name(sect)), K.sect.find(want, K.sect.name(sect)), sect, was, want, eol,
            same))
        : {Bool.or(String.eq(K.body(_), K.body(sect)), Laws.holds(K.patched(behind, was, want, eol), K.body(sect)))
          == True{} : Bool}
      %Equal.sym(Bool, String.eq(K.body(sect), K.body(sect)), True{}, Eq.string_eq_self(K.body(sect)))
        : {Bool.or(_, Laws.holds(K.patched(behind, was, want, eol), K.body(sect))) == True{} : Bool}
      {==}
    case +hd <> +tl:
      or_right(
        String.eq(K.body(K.sect.old(K.sect.find(was, K.sect.name(hd)), K.sect.find(want, K.sect.name(hd)), hd, was,
          want, eol)), K.body(sect)),
        Laws.holds(K.patched(List.append(&2, K.Block, tl, sect <> behind), was, want, eol), K.body(sect)),
        patched_holds(tl, sect, behind, was, want, eol, same))

# behind the first or in front of it, the same are there
def put_holds(
  behind: Bool,
  +sect: K.Block,
  +first: K.Block,
  +tail: List<&2, K.Block>,
  +further: List<&2, K.Block>,
  +text: String,
  +ih: {Laws.holds(further, text) == Bool.or(String.eq(K.body(sect), text), Laws.holds(tail, text)) : Bool}
) -> {Laws.holds(K.order.put(behind, sect, first, tail, further), text)
  == Bool.or(String.eq(K.body(sect), text), Laws.holds(first <> tail, text)) : Bool}:
  match behind:
    case True{}:
      Equal.trans(Bool, Bool.or(String.eq(K.body(first), text), Laws.holds(further, text)),
        Bool.or(String.eq(K.body(first), text), Bool.or(String.eq(K.body(sect), text), Laws.holds(tail, text))),
        Bool.or(String.eq(K.body(sect), text), Bool.or(String.eq(K.body(first), text), Laws.holds(tail, text))),
        Equal.cong(Bool, Bool, x => Bool.or(String.eq(K.body(first), text), x), Laws.holds(further, text),
          Bool.or(String.eq(K.body(sect), text), Laws.holds(tail, text)), ih),
        or_swap(String.eq(K.body(first), text), String.eq(K.body(sect), text), Laws.holds(tail, text)))
    case False{}:
      {==}

# the same of one step
def step_holds(
  ahead: Bool,
  +sect: K.Block,
  +first: K.Block,
  +tail: List<&2, K.Block>,
  more: K.Placed,
  +text: String,
  +ih: {Laws.holds(K.Placed.sects(more), text) == Bool.or(String.eq(K.body(sect), text), Laws.holds(tail, text)) : Bool}
) -> {Laws.holds(K.Placed.sects(K.order.step(ahead, sect, first, tail, more)), text)
  == Bool.or(String.eq(K.body(sect), text), Laws.holds(first <> tail, text)) : Bool}:
  match more:
    case K.Placed{found, +further}:
      put_holds(Bool.or(ahead, found), sect, first, tail, further, text, ih)

# one section put in order is one more section found
def ins_holds(
  +sect: K.Block,
  ss: List<&2, K.Block>,
  +want: List<&2, K.Block>,
  +text: String
) -> {Laws.holds(K.Placed.sects(K.order.ins(sect, ss, want)), text)
  == Bool.or(String.eq(K.body(sect), text), Laws.holds(ss, text)) : Bool}:
  match ss:
    case []:
      {==}
    case +hd <> +tl:
      step_holds(K.ahead(hd, sect, want), sect, hd, tl, K.order.ins(sect, tl, want), text,
        ins_holds(sect, tl, want, text))

# ordering keeps the same sections
def order_holds(
  ss: List<&2, K.Block>,
  +want: List<&2, K.Block>,
  +text: String
) -> {Laws.holds(K.order(ss, want), text) == Laws.holds(ss, text) : Bool}:
  match ss:
    case []:
      {==}
    case +hd <> +tl:
      Equal.trans(Bool, Laws.holds(K.order(hd <> tl, want), text),
        Bool.or(String.eq(K.body(hd), text), Laws.holds(K.order(tl, want), text)),
        Laws.holds(hd <> tl, text),
        ins_holds(hd, K.order(tl, want), want, text),
        Equal.cong(Bool, Bool, x => Bool.or(String.eq(K.body(hd), text), x), Laws.holds(K.order(tl, want), text),
          Laws.holds(tl, text), order_holds(tl, want, text)))

# what stands above a section is no part of its body
def regap_body(sect: K.Block, +gap: String) -> {K.body(K.regap.one(sect, gap)) == K.body(sect) : String}:
  match sect:
    case K.Block{g, lead, name, head, keys}:
      {==}

# a section given something above it has it
def regap_gap(sect: K.Block, +gap: String) -> {K.sect.gap(K.regap.one(sect, gap)) == gap : String}:
  match sect:
    case K.Block{g, lead, name, head, keys}:
      {==}

# so ordering and giving the gaps back loses no section
def regap_holds(
  ss: List<&2, K.Block>,
  gs: List<&2, String>,
  +text: String
) -> {Laws.holds(K.regap(ss, gs), text) == Laws.holds(ss, text) : Bool}:
  match ss:
    case []:
      {==}
    case +hd <> +tl:
      match gs:
        case []:
          {==}
        case +g <> +more:
          %Equal.sym(String, K.body(K.regap.one(hd, g)), K.body(hd), regap_body(hd, g))
            : {Bool.or(String.eq(_, text), Laws.holds(K.regap(tl, more), text))
              == Bool.or(String.eq(K.body(hd), text), Laws.holds(tl, text)) : Bool}
          Equal.cong(Bool, Bool, x => Bool.or(String.eq(K.body(hd), text), x),
            Laws.holds(K.regap(tl, more), text), Laws.holds(tl, text), regap_holds(tl, more, text))

# further on, in front or behind, none is lost
def addput_holds(
  further: Bool,
  before: Bool,
  +new: K.Block,
  +first: K.Block,
  +tail: List<&2, K.Block>,
  +rest: List<&2, K.Block>,
  +text: String,
  +e: {Laws.holds(first <> tail, text) == True{} : Bool},
  ih: {Laws.holds(tail, text) == True{} : Bool} -> {Laws.holds(rest, text) == True{} : Bool}
) -> {Laws.holds(K.add.put(further, before, new, first, tail, rest), text) == True{} : Bool}:
  match further:
    case True{}:
      or_keep(String.eq(K.body(first), text), Laws.holds(tail, text), Laws.holds(rest, text), e, ih)
    case False{}:
      match before:
        case True{}:
          or_right(String.eq(K.body(new), text), Laws.holds(first <> tail, text), e)
        case False{}:
          or_keep(String.eq(K.body(first), text), Laws.holds(tail, text), Laws.holds(new <> tail, text), e,
            es => or_right(String.eq(K.body(new), text), Laws.holds(tail, text), es))

# a section added takes none away
def add_holds(
  +new: K.Block,
  ss: List<&2, K.Block>,
  +at: U32,
  +text: String,
  +e: {Laws.holds(ss, text) == True{} : Bool}
) -> {Laws.holds(K.add.ins(new, ss, at), text) == True{} : Bool}:
  match ss:
    case []:
      Eq.bit.absurd(&2, {Laws.holds(K.add.ins(new, [], at), text) == True{} : Bool}, e)
    case +hd <> +tl:
      addput_holds(K.any.under(tl, at), K.over(hd, at), new, hd, tl, K.add.ins(new, tl, at), text, e,
        es => add_holds(new, tl, at, text, es))

# one of the new ledger's sections added, or not
def one_holds(
  add: Bool,
  +new: K.Block,
  +ss: List<&2, K.Block>,
  +gap: String,
  +eol: String,
  +text: String,
  +e: {Laws.holds(ss, text) == True{} : Bool}
) -> {Laws.holds(K.adds.one(add, new, ss, gap, eol), text) == True{} : Bool}:
  match add:
    case True{}:
      add_holds(K.adds.as(new, gap, eol), ss, K.rank(K.sect.name(new)), text, e)
    case False{}:
      e

# and all of them
def added_holds(
  news: List<&2, K.Block>,
  +olds: List<&2, K.Block>,
  +was: List<&2, K.Block>,
  +wants: List<&2, K.Block>,
  +acc: List<&2, K.Block>,
  +eol: String,
  +text: String,
  +e: {Laws.holds(acc, text) == True{} : Bool}
) -> {Laws.holds(K.added(news, olds, was, wants, acc, eol), text) == True{} : Bool}:
  match news:
    case []:
      e
    case +hd <> +tl:
      added_holds(tl, olds, was, wants,
        K.adds.one(K.adds.is(hd, olds, was, wants), hd, acc, K.apart(olds, eol), eol), eol, text,
        one_holds(K.adds.is(hd, olds, was, wants), hd, acc, K.apart(olds, eol), eol, text, e))

def Laws.unchanged_section_stands(ahead, sect, behind, was, want, eol, same):
  +olds = List.append(&2, K.Block, ahead, sect <> behind)
  +left = K.patched(olds, was, want, eol)
  added_holds(want, olds, was, want, K.regap(K.order(left, want), K.gaps(left)), eol, K.body(sect),
    Equal.trans(Bool, Laws.holds(K.regap(K.order(left, want), K.gaps(left)), K.body(sect)),
      Laws.holds(left, K.body(sect)), True{},
      Equal.trans(Bool, Laws.holds(K.regap(K.order(left, want), K.gaps(left)), K.body(sect)),
        Laws.holds(K.order(left, want), K.body(sect)), Laws.holds(left, K.body(sect)),
        regap_holds(K.order(left, want), K.gaps(left), K.body(sect)),
        order_holds(left, want, K.body(sect))),
      patched_holds(ahead, sect, behind, was, want, eol, same)))

# ---------------------------------------------------------------------------
# comments that stand alone

# whether there is one of these for every section
def fits(ss: List<&2, K.Block>, gs: List<&2, String>) -> Bool:
  match ss:
    case []:
      match gs:
        case []:
          True{}
        case _g <> _more:
          False{}
    case _hd <> tl:
      match gs:
        case []:
          False{}
        case _g <> more:
          fits(tl, more)

# whether this gap is among these
def among(gs: List<&2, String>, +gap: String) -> Bool:
  match gs:
    case []:
      False{}
    case hd <> tl:
      rest = among(tl, gap)
      Bool.or(String.eq(hd, gap), rest)

# behind the first or in front of it
def insput_fits(
  behind: Bool,
  +sect: K.Block,
  +first: K.Block,
  +tail: List<&2, K.Block>,
  +further: List<&2, K.Block>,
  +g: String,
  +g0: String,
  +more: List<&2, String>,
  +e: {fits(tail, more) == True{} : Bool},
  +ih: {fits(further, g0 <> more) == True{} : Bool}
) -> {fits(K.order.put(behind, sect, first, tail, further), g <> (g0 <> more)) == True{} : Bool}:
  match behind:
    case True{}:
      ih
    case False{}:
      e

# the same of one step
def step_fits(
  ahead: Bool,
  +sect: K.Block,
  +first: K.Block,
  +tail: List<&2, K.Block>,
  placed: K.Placed,
  +g: String,
  +g0: String,
  +more: List<&2, String>,
  +e: {fits(tail, more) == True{} : Bool},
  +ih: {fits(K.Placed.sects(placed), g0 <> more) == True{} : Bool}
) -> {fits(K.Placed.sects(K.order.step(ahead, sect, first, tail, placed)), g <> (g0 <> more)) == True{} : Bool}:
  match placed:
    case K.Placed{found, +further}:
      insput_fits(Bool.or(ahead, found), sect, first, tail, further, g, g0, more, e, ih)

# one more section, one more gap
def ins_fits(
  +sect: K.Block,
  ss: List<&2, K.Block>,
  +want: List<&2, K.Block>,
  +g: String,
  gs: List<&2, String>,
  +e: {fits(ss, gs) == True{} : Bool}
) -> {fits(K.Placed.sects(K.order.ins(sect, ss, want)), g <> gs) == True{} : Bool}:
  match ss:
    case []:
      e
    case +hd <> +tl:
      match gs:
        case []:
          Eq.bit.absurd(&2, {fits(K.Placed.sects(K.order.ins(sect, hd <> tl, want)), [g]) == True{} : Bool}, e)
        case +g0 <> +more:
          step_fits(K.ahead(hd, sect, want), sect, hd, tl, K.order.ins(sect, tl, want), g, g0, more, e,
            ins_fits(sect, tl, want, g0, more, e))

# ordering keeps as many sections as there were gaps
def order_fits(
  ss: List<&2, K.Block>,
  +want: List<&2, K.Block>
) -> {fits(K.order(ss, want), K.gaps(ss)) == True{} : Bool}:
  match ss:
    case []:
      {==}
    case +hd <> +tl:
      ins_fits(hd, K.order(tl, want), want, K.sect.gap(hd), K.gaps(tl), order_fits(tl, want))

# sections given these gaps have them
def regap_gaps(
  ss: List<&2, K.Block>,
  gs: List<&2, String>,
  +gap: String,
  +e: {fits(ss, gs) == True{} : Bool},
  +has: {among(gs, gap) == True{} : Bool}
) -> {Laws.holds.gap(K.regap(ss, gs), gap) == True{} : Bool}:
  match ss:
    case []:
      match gs:
        case []:
          Eq.bit.absurd(&2, {Laws.holds.gap([], gap) == True{} : Bool}, has)
        case +g <> +more:
          Eq.bit.absurd(&2, {Laws.holds.gap([], gap) == True{} : Bool}, e)
    case +hd <> +tl:
      match gs:
        case []:
          Eq.bit.absurd(&2, {Laws.holds.gap(hd <> tl, gap) == True{} : Bool}, e)
        case +g <> +more:
          %Equal.sym(String, K.sect.gap(K.regap.one(hd, g)), g, regap_gap(hd, g))
            : {Bool.or(String.eq(_, gap), Laws.holds.gap(K.regap(tl, more), gap)) == True{} : Bool}
          or_keep(String.eq(g, gap), among(more, gap), Laws.holds.gap(K.regap(tl, more), gap), has,
            es => regap_gaps(tl, more, gap, e, es))

# a section that says a comment above it keeps it, whatever becomes of it
def gone_gap(
  sect: K.Block,
  to: Maybe<&2, K.Block>,
  +said: {String.contains(K.sect.gap(sect), "#") == True{} : Bool}
) -> {K.sect.gap(K.sect.gone(sect, to)) == K.sect.gap(sect) : String}:
  match sect to:
    case K.Block{+gap, +lead, +name, +head, +keys} Some{new}:
      match new:
        case K.Block{g, l, n, h, k}:
          {==}
    case K.Block{+gap, +lead, +name, +head, +keys} None{}:
      %Equal.sym(Bool, String.contains(gap, "#"), True{}, said)
        : {Bool.pick(String, _, gap, "") == gap : String}
      {==}

# a section changed keeps what stands above it
def kept_gap(
  same: Bool,
  +sect: K.Block,
  +was: K.Block,
  +want: K.Block,
  +eol: String
) -> {K.sect.gap(K.sect.kept(same, sect, was, want, eol)) == K.sect.gap(sect) : String}:
  match same:
    case True{}:
      {==}
    case False{}:
      match sect:
        case K.Block{gap, lead, name, head, keys}:
          match was:
            case K.Block{g0, l0, n0, h0, ks0}:
              match want:
                case K.Block{g1, l1, n1, h1, ks1}:
                  {==}

# whatever the two renderings have of it
def old_gap(
  before: Maybe<&2, K.Block>,
  now: Maybe<&2, K.Block>,
  +sect: K.Block,
  +wases: List<&2, K.Block>,
  +wants: List<&2, K.Block>,
  +eol: String,
  +said: {String.contains(K.sect.gap(sect), "#") == True{} : Bool}
) -> {K.sect.gap(K.sect.old(before, now, sect, wases, wants, eol)) == K.sect.gap(sect) : String}:
  match before:
    case None{}:
      {==}
    case Some{+was}:
      match now:
        case Some{+new}:
          kept_gap(K.sect.same(was, new), sect, was, new, eol)
        case None{}:
          gone_gap(sect, K.renamed(wants, wases, was), said)

# so the gap of a section is among those of the patched ones
def patched_gap(
  ahead: List<&2, K.Block>,
  +sect: K.Block,
  +behind: List<&2, K.Block>,
  +was: List<&2, K.Block>,
  +want: List<&2, K.Block>,
  +eol: String,
  +said: {String.contains(K.sect.gap(sect), "#") == True{} : Bool}
) -> {among(K.gaps(K.patched(List.append(&2, K.Block, ahead, sect <> behind), was, want, eol)), K.sect.gap(sect))
  == True{} : Bool}:
  match ahead:
    case []:
      %Equal.sym(String,
          K.sect.gap(K.sect.old(K.sect.find(was, K.sect.name(sect)), K.sect.find(want, K.sect.name(sect)), sect, was,
            want, eol)),
          K.sect.gap(sect),
          old_gap(K.sect.find(was, K.sect.name(sect)), K.sect.find(want, K.sect.name(sect)), sect, was, want, eol,
            said))
        : {Bool.or(String.eq(_, K.sect.gap(sect)), among(K.gaps(K.patched(behind, was, want, eol)), K.sect.gap(sect)))
          == True{} : Bool}
      %Equal.sym(Bool, String.eq(K.sect.gap(sect), K.sect.gap(sect)), True{}, Eq.string_eq_self(K.sect.gap(sect)))
        : {Bool.or(_, among(K.gaps(K.patched(behind, was, want, eol)), K.sect.gap(sect))) == True{} : Bool}
      {==}
    case +hd <> +tl:
      or_right(
        String.eq(K.sect.gap(K.sect.old(K.sect.find(was, K.sect.name(hd)), K.sect.find(want, K.sect.name(hd)), hd, was,
          want, eol)), K.sect.gap(sect)),
        among(K.gaps(K.patched(List.append(&2, K.Block, tl, sect <> behind), was, want, eol)), K.sect.gap(sect)),
        patched_gap(tl, sect, behind, was, want, eol, said))

# further on, in front or behind, none is lost
def addput_gap(
  further: Bool,
  before: Bool,
  +new: K.Block,
  +first: K.Block,
  +tail: List<&2, K.Block>,
  +rest: List<&2, K.Block>,
  +gap: String,
  +e: {Laws.holds.gap(first <> tail, gap) == True{} : Bool},
  ih: {Laws.holds.gap(tail, gap) == True{} : Bool} -> {Laws.holds.gap(rest, gap) == True{} : Bool}
) -> {Laws.holds.gap(K.add.put(further, before, new, first, tail, rest), gap) == True{} : Bool}:
  match further:
    case True{}:
      or_keep(String.eq(K.sect.gap(first), gap), Laws.holds.gap(tail, gap), Laws.holds.gap(rest, gap), e, ih)
    case False{}:
      match before:
        case True{}:
          or_right(String.eq(K.sect.gap(new), gap), Laws.holds.gap(first <> tail, gap), e)
        case False{}:
          or_keep(String.eq(K.sect.gap(first), gap), Laws.holds.gap(tail, gap), Laws.holds.gap(new <> tail, gap), e,
            es => or_right(String.eq(K.sect.gap(new), gap), Laws.holds.gap(tail, gap), es))

# a section added takes no gap away
def add_gap(
  +new: K.Block,
  ss: List<&2, K.Block>,
  +at: U32,
  +gap: String,
  +e: {Laws.holds.gap(ss, gap) == True{} : Bool}
) -> {Laws.holds.gap(K.add.ins(new, ss, at), gap) == True{} : Bool}:
  match ss:
    case []:
      Eq.bit.absurd(&2, {Laws.holds.gap(K.add.ins(new, [], at), gap) == True{} : Bool}, e)
    case +hd <> +tl:
      addput_gap(K.any.under(tl, at), K.over(hd, at), new, hd, tl, K.add.ins(new, tl, at), gap, e,
        es => add_gap(new, tl, at, gap, es))

# one of the new ledger's sections added, or not
def one_gap(
  add: Bool,
  +new: K.Block,
  +ss: List<&2, K.Block>,
  +apart: String,
  +eol: String,
  +gap: String,
  +e: {Laws.holds.gap(ss, gap) == True{} : Bool}
) -> {Laws.holds.gap(K.adds.one(add, new, ss, apart, eol), gap) == True{} : Bool}:
  match add:
    case True{}:
      add_gap(K.adds.as(new, apart, eol), ss, K.rank(K.sect.name(new)), gap, e)
    case False{}:
      e

# and all of them
def added_gap(
  news: List<&2, K.Block>,
  +olds: List<&2, K.Block>,
  +was: List<&2, K.Block>,
  +wants: List<&2, K.Block>,
  +acc: List<&2, K.Block>,
  +eol: String,
  +gap: String,
  +e: {Laws.holds.gap(acc, gap) == True{} : Bool}
) -> {Laws.holds.gap(K.added(news, olds, was, wants, acc, eol), gap) == True{} : Bool}:
  match news:
    case []:
      e
    case +hd <> +tl:
      added_gap(tl, olds, was, wants,
        K.adds.one(K.adds.is(hd, olds, was, wants), hd, acc, K.apart(olds, eol), eol), eol, gap,
        one_gap(K.adds.is(hd, olds, was, wants), hd, acc, K.apart(olds, eol), eol, gap, e))

def Laws.lone_comment_stays(ahead, sect, behind, was, want, eol, said):
  +olds = List.append(&2, K.Block, ahead, sect <> behind)
  +left = K.patched(olds, was, want, eol)
  added_gap(want, olds, was, want, K.regap(K.order(left, want), K.gaps(left)), eol, K.sect.gap(sect),
    regap_gaps(K.order(left, want), K.gaps(left), K.sect.gap(sect), order_fits(left, want),
      patched_gap(ahead, sect, behind, was, want, eol, said)))

# ---------------------------------------------------------------------------
# putting together

def Laws.patch_writes_the_pieces(old, was, want, eol):
  match old:
    case K.Sheet{olds, tail}:
      match was:
        case K.Sheet{ws, t0}:
          match want:
            case K.Sheet{ns, t1}:
              {==}

def Laws.part_stands(ahead, part, behind, eol):
  match ahead:
    case []:
      {==}
    case +hd <> +tl:
      +after : List<&2, String> = part <> behind
      +all = List.append(&2, String, tl, after)
      +sm = K.seam(Bool.and(K.open(hd), Bool.not(String.is_empty(K.glue(all, eol)))), eol)
      +pre = Laws.before(tl, after, eol)
      +end = K.glue(after, eol)
      Equal.trans(String, String.append(hd, String.append(sm, K.glue(all, eol))),
        String.append(hd, String.append(sm, String.append(pre, end))),
        String.append(String.append(hd, String.append(sm, pre)), end),
        Equal.cong(String, String, x => String.append(hd, String.append(sm, x)), K.glue(all, eol),
          String.append(pre, end), Laws.part_stands(tl, part, behind, eol)),
        Equal.sym(String, String.append(String.append(hd, String.append(sm, pre)), end),
          String.append(hd, String.append(sm, String.append(pre, end))),
          three(hd, sm, pre, end)))

def Laws.part_leads(part, behind, eol):
  {==}

# ---------------------------------------------------------------------------
# keys

# keys in front take none away
def app_holds(
  ks: List<&2, K.Entry>,
  +rest: List<&2, K.Entry>,
  +text: String,
  +e: {Laws.holds.key(rest, text) == True{} : Bool}
) -> {Laws.holds.key(List.append(&2, K.Entry, ks, rest), text) == True{} : Bool}:
  match ks:
    case []:
      e
    case +hd <> +tl:
      or_right(String.eq(K.key.text(hd), text), Laws.holds.key(List.append(&2, K.Entry, tl, rest), text),
        app_holds(tl, rest, text, e))

# the added keys put here or not take no key away
def walk_add_holds(
  here: Bool,
  adds: List<&2, K.Entry>,
  +rest: List<&2, K.Entry>,
  +text: String,
  +e: {Laws.holds.key(rest, text) == True{} : Bool}
) -> {Laws.holds.key(K.walk.add(here, adds, rest), text) == True{} : Bool}:
  match here:
    case True{}:
      app_holds(adds, rest, text, e)
    case False{}:
      e

def Laws.unchanged_key_stands(ahead, key, behind, was, want, adds, placed, stays):
  match ahead:
    case []:
      +f = K.key.fate(key, was, want)
      +here = Bool.and(K.fate.goes(f), Bool.not(placed))
      +tail = K.walk.add(here, adds, K.walk(behind, was, want, adds, Bool.or(placed, K.fate.goes(f))))
      %Equal.sym(K.Fate, K.key.fate(key, was, want), K.Stays{}, stays)
        : {Bool.or(String.eq(K.key.text(K.key.put(_, key)), K.key.text(key)), Laws.holds.key(tail, K.key.text(key)))
          == True{} : Bool}
      %Equal.sym(Bool, String.eq(K.key.text(key), K.key.text(key)), True{}, Eq.string_eq_self(K.key.text(key)))
        : {Bool.or(_, Laws.holds.key(tail, K.key.text(key))) == True{} : Bool}
      {==}
    case +hd <> +tl:
      +f = K.key.fate(hd, was, want)
      +here = Bool.and(K.fate.goes(f), Bool.not(placed))
      +next = Bool.or(placed, K.fate.goes(f))
      +walked = K.walk(List.append(&2, K.Entry, tl, key <> behind), was, want, adds, next)
      or_right(String.eq(K.key.text(K.key.put(f, hd)), K.key.text(key)),
        Laws.holds.key(K.walk.add(here, adds, walked), K.key.text(key)),
        walk_add_holds(here, adds, walked, K.key.text(key),
          Laws.unchanged_key_stands(tl, key, behind, was, want, adds, next, stays)))

def Laws.unknown_key_stays(above, note, name, text, was, want, before, after):
  %Equal.sym(Maybe<&2, String>, K.key.find(was, name), None{}, before)
    : {K.fate(_, K.key.find(want, name)) == K.Stays{} : K.Fate}
  %Equal.sym(Maybe<&2, String>, K.key.find(want, name), None{}, after)
    : {K.fate(None{}, _) == K.Stays{} : K.Fate}
  {==}

def Laws.default_takes_new_value(line):
  {==}

def Laws.same_key_stays(line):
  %Equal.sym(Bool, String.eq(line, line), True{}, Eq.string_eq_self(line))
    : {K.fate.same(_, line) == K.Stays{} : K.Fate}
  {==}

def Laws.edited_section_keeps_header(sect, was, want, eol):
  match sect:
    case K.Block{gap, lead, name, head, keys}:
      match was:
        case K.Block{g0, l0, n0, h0, ks0}:
          match want:
            case K.Block{g1, l1, n1, h1, ks1}:
              {==}

# ---------------------------------------------------------------------------
# a line cut into its parts

# what a cut took and what it left
def joined(cut: K.Cut) -> String:
  match cut:
    case K.Cut{taken, rest}:
      String.append(taken, rest)

# a character put in front of what was taken is in front of the whole
def put_joined(+ch: Char, cut: K.Cut) -> {joined(K.cut.put(ch, cut)) == SCon{ch, joined(cut)} : String}:
  match cut:
    case K.Cut{taken, rest}:
      {==}

# the same, followed by what the cut after it loses nothing of
def more_joined(
  +ch: Char,
  +tail: String,
  +more: K.Cut,
  +ih: {joined(more) == tail : String}
) -> {joined(K.cut.put(ch, more)) == SCon{ch, tail} : String}:
  Equal.trans(String, joined(K.cut.put(ch, more)), SCon{ch, joined(more)}, SCon{ch, tail},
    put_joined(ch, more), Equal.cong(String, String, x => SCon{ch, x}, joined(more), tail, ih))

# a cut that may stop here
def stop_joined(
  stop: Bool,
  +ch: Char,
  +tail: String,
  +more: K.Cut,
  +ih: {joined(more) == tail : String}
) -> {joined(K.cut.stop(stop, ch, tail, more)) == SCon{ch, tail} : String}:
  match stop:
    case True{}:
      {==}
    case False{}:
      more_joined(ch, tail, more, ih)

# blanks
def blanks_joined(text: String) -> {joined(K.cut.blanks(text)) == text : String}:
  match text:
    case SNil{}:
      {==}
    case SCon{+h, +t}:
      stop_joined(Bool.not(Bool.or(Char.is_eq(h, ' '), Char.is_eq(h, '\t'))), h, t, K.cut.blanks(t),
        blanks_joined(t))

# the character looked for
def last_joined(
  hit: Bool,
  +ch: Char,
  +tail: String,
  +more: K.Cut,
  +ih: {joined(more) == tail : String}
) -> {joined(K.cut.last(hit, ch, tail, more)) == SCon{ch, tail} : String}:
  match hit:
    case True{}:
      {==}
    case False{}:
      more_joined(ch, tail, more, ih)

# up to a character
def past_joined(text: String, +ch: Char) -> {joined(K.cut.past(text, ch)) == text : String}:
  match text:
    case SNil{}:
      {==}
    case SCon{+h, +t}:
      last_joined(Char.is_eq(h, ch), h, t, K.cut.past(t, ch), past_joined(t, ch))

# a bare word
def bare_joined(text: String) -> {joined(K.cut.bare(text)) == text : String}:
  match text:
    case SNil{}:
      {==}
    case SCon{+h, +t}:
      stop_joined(Bool.or(K.space(h), Char.is_eq(h, '#')), h, t, K.cut.bare(t), bare_joined(t))

# a string or a bare word
def quoted_joined(
  quoted: Bool,
  +ch: Char,
  +tail: String
) -> {joined(K.cut.quoted(quoted, ch, tail)) == SCon{ch, tail} : String}:
  match quoted:
    case True{}:
      more_joined(ch, tail, K.cut.past(tail, ch), past_joined(tail, ch))
    case False{}:
      bare_joined(SCon{ch, tail})

# any value
def value_joined(text: String) -> {joined(K.cut.value(text)) == text : String}:
  match text:
    case SNil{}:
      {==}
    case SCon{+h, +t}:
      quoted_joined(Bool.or(Char.is_eq(h, '"'), Char.is_eq(h, '\'')), h, t)

# the parts, one after another
def whole(+parts: K.Parts) -> String:
  String.append(K.Parts.head(parts), String.append(K.Parts.value(parts), K.Parts.trail(parts)))

# the value and what follows it, after what came before
def value_whole(
  +head: String,
  cut: K.Cut
) -> {whole(K.pair.value(head, cut)) == String.append(head, joined(cut)) : String}:
  match cut:
    case K.Cut{taken, rest}:
      {==}

# the spacing after `=`
def space_whole(
  +head: String,
  cut: K.Cut,
  +all: String,
  +e: {joined(cut) == all : String}
) -> {whole(K.pair.space(head, cut)) == String.append(head, all) : String}:
  match cut:
    case K.Cut{+taken, +rest}:
      Equal.trans(String, whole(K.pair.value(String.append(head, taken), K.cut.value(rest))),
        String.append(String.append(head, taken), rest), String.append(head, all),
        Equal.trans(String, whole(K.pair.value(String.append(head, taken), K.cut.value(rest))),
          String.append(String.append(head, taken), joined(K.cut.value(rest))),
          String.append(String.append(head, taken), rest),
          value_whole(String.append(head, taken), K.cut.value(rest)),
          Equal.cong(String, String, x => String.append(String.append(head, taken), x), joined(K.cut.value(rest)),
            rest, value_joined(rest))),
        Equal.trans(String, String.append(String.append(head, taken), rest),
          String.append(head, String.append(taken, rest)), String.append(head, all),
          Eq.append_assoc(head, taken, rest),
          Equal.cong(String, String, x => String.append(head, x), String.append(taken, rest), all, e)))

# the key up to its `=`
def key_whole(cut: K.Cut) -> {whole(K.pair.key(cut)) == joined(cut) : String}:
  match cut:
    case K.Cut{+taken, +rest}:
      space_whole(taken, K.cut.blanks(rest), rest, blanks_joined(rest))

def Laws.line_cut_loses_nothing(line):
  Equal.trans(String, whole(K.pair.key(K.cut.past(line, '='))), joined(K.cut.past(line, '=')), line,
    key_whole(K.cut.past(line, '=')), past_joined(line, '='))

# one line's value in another's place
def revalue_parts(
  old: K.Parts,
  new: K.Parts
) -> {K.revalue.put(old, new)
  == String.append(K.Parts.head(old), String.append(K.Parts.value(new), K.Parts.trail(old))) : String}:
  match old:
    case K.Parts{head, value, trail}:
      match new:
        case K.Parts{h, v, t}:
          {==}

def Laws.value_alone_changes(old, new):
  revalue_parts(K.pair(old), K.pair(new))
