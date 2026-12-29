# proofs of laws/LockReadsSourceFronts.bend
import Base
import ../src/check/eq.bend as Eq
import ../src/check/str.bend as Str
import ../src/pkg/pkg.bend as K
import ../src/lock/front.bend as Front
import ../src/lock/world.bend as W
import ../src/lock/book.bend as Book
import ../src/lock/lock.bend as L
import ../src/lock/plan.bend as P
import ../src/ledger/manifest.bend as M
import ../src/ws/workspace.bend as WS
import ../src/doctor/world.bend as DW
import ../src/doctor/plan.bend as DP
import ../laws/LockReadsSourceFronts.bend as Laws
import ./PlainLockReadsImporters.bend as Sift
import ./lemmas/SameImports.bend as M1

# ---------------------------------------------------------------------------
# where the header ends

# LAW: a line that ends the header is where its reading stops, whatever the
# lines after it are, and any other line leaves that to them
law line_same:
  for stmt: K.Stmt
  for +a: String
  for +b: String
  for +mods: List<&2, String>
  for ih: @ms: List<&2, String> -> @e: {Front.ended.go(a, False{}, "") == True{} : Bool}
    -> {K.header.go(b, False{}, "", ms) == K.header.go(a, False{}, "", ms) : List<&2, String>}
  for e: {Front.ended.line(stmt, _u => Front.ended.go(a, False{}, "")) == True{} : Bool}
  {K.header.line(stmt, mods, ms => K.header.go(b, False{}, "", ms))
    == K.header.line(stmt, mods, ms => K.header.go(a, False{}, "", ms)) : List<&2, String>}

def line_same(stmt, _a, _b, mods, ih, e):
  match stmt:
    case K.SNone{}:
      ih(mods)(e)
    case K.SForeign{_at}:
      ih(mods)(e)
    case K.SMod{spec}:
      ih(spec <> mods)(e)
    case K.SBody{}:
      {==}

# LAW: one character of a line is read the same whatever follows, when the
# text after it is
law char_same:
  for ends: Bool
  for +a: String
  for +b: String
  for +ch: Char
  for +line: String
  for +mods: List<&2, String>
  for ih: @sk: Bool -> @ln: String -> @ms: List<&2, String>
    -> @e: {Front.ended.go(a, sk, ln) == True{} : Bool}
    -> {K.header.go(b, sk, ln, ms) == K.header.go(a, sk, ln, ms) : List<&2, String>}
  for e: {Front.ended.char(ends,
      _u => Front.ended.line(K.stmt_of(K.trim(String.reverse(line))), _w => Front.ended.go(a, False{}, "")),
      _v => Front.ended.go(a, K.header.hash(line, ch), SCon{ch, line})) == True{} : Bool}
  {K.header.char(ends,
      _u => K.header.line(K.stmt_of(K.trim(String.reverse(line))), mods,
        ms => K.header.go(b, False{}, "", ms)),
      _v => K.header.go(b, K.header.hash(line, ch), SCon{ch, line}, mods))
    == K.header.char(ends,
      _u => K.header.line(K.stmt_of(K.trim(String.reverse(line))), mods,
        ms => K.header.go(a, False{}, "", ms)),
      _v => K.header.go(a, K.header.hash(line, ch), SCon{ch, line}, mods)) : List<&2, String>}

def char_same(ends, a, b, ch, line, mods, ih, e):
  match ends:
    case True{}:
      line_same(K.stmt_of(K.trim(String.reverse(line))), a, b, mods, ih(False{})(""), e)
    case False{}:
      ih(K.header.hash(line, ch))(SCon{ch, line})(mods)(e)

# LAW: a text whose header has ended is read the same with more after it
law text_same:
  for text: String
  for skip: Bool
  for +line: String
  for +mods: List<&2, String>
  for +rest: String
  for e: {Front.ended.go(text, skip, line) == True{} : Bool}
  {K.header.go(text ++ rest, skip, line, mods) == K.header.go(text, skip, line, mods) : List<&2, String>}

def text_same(text, skip, line, mods, rest, e):
  match text skip:
    case SNil{} True{}:
      Eq.bit.absurd(&2,
        {K.header.go("" ++ rest, True{}, line, mods) == K.header.go("", True{}, line, mods) : List<&2, String>}, e)
    case SNil{} False{}:
      Eq.bit.absurd(&2,
        {K.header.go("" ++ rest, False{}, line, mods) == K.header.go("", False{}, line, mods) : List<&2, String>}, e)
    case SCon{+h, +t} True{}:
      text_same(t, Bool.not(Char.is_eq(h, '\n')), "", mods, rest, e)
    case SCon{+h, +t} False{}:
      char_same(Char.is_eq(h, '\n'), t, t ++ rest, h, line, mods,
        sk => ln => ms => ee => text_same(t, sk, ln, ms, rest, ee), e)

def Laws.header_ends_in_front(text, rest, e):
  Equal.cong(List<&2, String>, List<&2, String>, ms => List.reverse(&2, String, ms),
    K.header.go(text ++ rest, False{}, "", []), K.header.go(text, False{}, "", []),
    text_same(text, False{}, "", [], rest, e))

# ---------------------------------------------------------------------------
# a front whose last character is cut

# LAW: a text with nothing left to read has not ended its header
law none_left:
  for skip: Bool
  for +line: String
  {Front.ended.go("", skip, line) == False{} : Bool}

def none_left(skip, _line):
  match skip:
    case True{}:
      {==}
    case False{}:
      {==}

# LAW: a line says the same of the header when the lines after it do
law line_ended:
  for stmt: K.Stmt
  for +a: String
  for +b: String
  for ih: {Front.ended.go(b, False{}, "") == Front.ended.go(a, False{}, "") : Bool}
  {Front.ended.line(stmt, _w => Front.ended.go(b, False{}, ""))
    == Front.ended.line(stmt, _w => Front.ended.go(a, False{}, "")) : Bool}

def line_ended(stmt, _a, _b, ih):
  match stmt:
    case K.SNone{}:
      ih
    case K.SForeign{_at}:
      ih
    case K.SMod{_spec}:
      ih
    case K.SBody{}:
      {==}

law char_ended:
  for ends: Bool
  for +a: String
  for +b: String
  for +ch: Char
  for +line: String
  for ih: @sk: Bool -> @ln: String -> {Front.ended.go(b, sk, ln) == Front.ended.go(a, sk, ln) : Bool}
  {Front.ended.char(ends,
      _u => Front.ended.line(K.stmt_of(K.trim(String.reverse(line))), _w => Front.ended.go(b, False{}, "")),
      _v => Front.ended.go(b, K.header.hash(line, ch), SCon{ch, line}))
    == Front.ended.char(ends,
      _u => Front.ended.line(K.stmt_of(K.trim(String.reverse(line))), _w => Front.ended.go(a, False{}, "")),
      _v => Front.ended.go(a, K.header.hash(line, ch), SCon{ch, line})) : Bool}

def char_ended(ends, a, b, ch, line, ih):
  match ends:
    case True{}:
      line_ended(K.stmt_of(K.trim(String.reverse(line))), a, b, ih(False{})(""))
    case False{}:
      ih(K.header.hash(line, ch))(SCon{ch, line})

# LAW: a cut character ends no line, so it does not end a header
law cut_ended:
  for front: String
  for skip: Bool
  for +line: String
  {Front.ended.go(front ++ "\u{FFFD}", skip, line) == Front.ended.go(front, skip, line) : Bool}

def cut_ended(front, skip, line):
  match front skip:
    case SNil{} True{}:
      {==}
    case SNil{} False{}:
      none_left(K.header.hash(line, '\u{FFFD}'), SCon{'\u{FFFD}', line})
    case SCon{+h, +t} True{}:
      cut_ended(t, Bool.not(Char.is_eq(h, '\n')), "")
    case SCon{+h, +t} False{}:
      char_ended(Char.is_eq(h, '\n'), t, t ++ "\u{FFFD}", h, line, sk => ln => cut_ended(t, sk, ln))

# LAW: so a front ends the header when its whole characters do
law got_ended:
  for +front: String
  for cut: Bool
  {Front.ended(Laws.got(front, cut)) == Front.ended(front) : Bool}

def got_ended(front, cut):
  match cut:
    case True{}:
      cut_ended(front, False{}, "")
    case False{}:
      Equal.cong(String, Bool, t => Front.ended(t), front ++ "", front, Str.append_nil(front))

# LAW: a front that ends the header holds the imports of the whole file
law got_header:
  for +front: String
  for +cut: Bool
  for +rest: String
  for +e: {Front.ended(Laws.got(front, cut)) == True{} : Bool}
  {K.header(Laws.got(front, cut)) == K.header(front ++ rest) : List<&2, String>}

def got_header(front, cut, rest, e):
  +own : {Front.ended(front) == True{} : Bool} = Equal.trans(Bool, Front.ended(front),
    Front.ended(Laws.got(front, cut)), True{},
    Equal.sym(Bool, Front.ended(Laws.got(front, cut)), Front.ended(front), got_ended(front, cut)), e)
  Equal.trans(List<&2, String>, K.header(Laws.got(front, cut)), K.header(front), K.header(front ++ rest),
    Laws.header_ends_in_front(front, Bool.pick(String, cut, "\u{FFFD}", ""), own),
    Equal.sym(List<&2, String>, K.header(front ++ rest), K.header(front),
      Laws.header_ends_in_front(front, rest, own)))

# LAW: and what is read of a file holds them whether or not its front does
law read_header:
  for ended: Bool
  for +front: String
  for +cut: Bool
  for +rest: String
  for e: {Front.ended(Laws.got(front, cut)) == ended : Bool}
  {K.header(Bool.pick(String, ended, Laws.got(front, cut), front ++ rest)) == K.header(front ++ rest)
    : List<&2, String>}

def read_header(ended, front, cut, rest, e):
  match ended:
    case True{}:
      got_header(front, cut, rest, e)
    case False{}:
      {==}

# ---------------------------------------------------------------------------
# the sources read import what the whole ones do

# LAW: a source read gives the roots its whole file gives
law one_root:
  for part: Laws.Part
  {P.roots.one(Laws.source.read(part)) == P.roots.one(Laws.source.whole(part)) : List<&2, String>}

def one_root(part):
  match part:
    case Laws.Part{+at, +front, +cut, +rest}:
      Equal.cong(List<&2, String>, List<&2, String>,
        ms => Bool.pick(List<&2, String>, String.starts_with(at, ".ez/"), [], L.specs(ms)),
        K.header(Bool.pick(String, Front.ended(Laws.got(front, cut)), Laws.got(front, cut), front ++ rest)),
        K.header(front ++ rest), read_header(Front.ended(Laws.got(front, cut)), front, cut, rest, {==}))

# LAW: and the names
law one_name:
  for part: Laws.Part
  {P.roots.named.one(Laws.source.read(part)) == P.roots.named.one(Laws.source.whole(part))
    : List<&2, String>}

def one_name(part):
  match part:
    case Laws.Part{+at, +front, +cut, +rest}:
      Equal.cong(List<&2, String>, List<&2, String>,
        ms => Bool.pick(List<&2, String>, String.starts_with(at, ".ez/"), [], L.named(ms)),
        K.header(Bool.pick(String, Front.ended(Laws.got(front, cut)), Laws.got(front, cut), front ++ rest)),
        K.header(front ++ rest), read_header(Front.ended(Laws.got(front, cut)), front, cut, rest, {==}))

# LAW: a committed package's file gives no root
law away_root:
  for part: Laws.Part
  for e: {Front.vendored(Laws.part.at(part)) == True{} : Bool}
  {P.roots.one(Laws.source.whole(part)) == [] : List<&2, String>}

def away_root(part, e):
  match part:
    case Laws.Part{+at, +front, _cut, +rest}:
      Equal.cong(Bool, List<&2, String>,
        ez => Bool.pick(List<&2, String>, ez, [], L.specs(K.header(front ++ rest))),
        String.starts_with(at, ".ez/"), True{}, e)

# LAW: and no name
law away_name:
  for part: Laws.Part
  for e: {Front.vendored(Laws.part.at(part)) == True{} : Bool}
  {P.roots.named.one(Laws.source.whole(part)) == [] : List<&2, String>}

def away_name(part, e):
  match part:
    case Laws.Part{+at, +front, _cut, +rest}:
      Equal.cong(Bool, List<&2, String>,
        ez => Bool.pick(List<&2, String>, ez, [], L.named(K.header(front ++ rest))),
        String.starts_with(at, ".ez/"), True{}, e)

# LAW: a source kept in front of others is a source sifted in
law kept_put:
  for gone: Bool
  for +src: W.Source
  for +rest: List<&2, W.Source>
  {List.append(&2, W.Source, P.sift.put(gone, src, []), rest) == P.sift.put(gone, src, rest)
    : List<&2, W.Source>}

def kept_put(gone, _src, _rest):
  match gone:
    case True{}:
      {==}
    case False{}:
      {==}

# LAW: one file read or passed over gives the roots it gives whole
law put_root:
  for away: Bool
  for +part: Laws.Part
  for +kept: List<&2, W.Source>
  for +rest: List<&2, W.Source>
  for e: {Front.vendored(Laws.part.at(part)) == away : Bool}
  for er: {P.roots(kept) == P.roots(rest) : List<&2, String>}
  {P.roots(Laws.put(away, Laws.source.read(part), kept))
    == List.append(&2, String, P.roots.one(Laws.source.whole(part)), P.roots(rest)) : List<&2, String>}

def put_root(away, part, kept, rest, e, er):
  match away:
    case True{}:
      %Equal.sym(List<&2, String>, P.roots.one(Laws.source.whole(part)), [], away_root(part, e))
        : {P.roots(kept) == List.append(&2, String, _, P.roots(rest)) : List<&2, String>}
      er
    case False{}:
      +src = Laws.source.read(part)
      %one_root(part)
        : {P.roots(Laws.put(False{}, src, kept)) == List.append(&2, String, _, P.roots(rest)) : List<&2, String>}
      %Equal.sym(List<&2, W.Source>, Laws.put(False{}, src, kept), P.sift.put(P.rootless(src), src, kept),
        kept_put(P.rootless(src), src, kept))
        : {P.roots(_) == List.append(&2, String, P.roots.one(src), P.roots(rest)) : List<&2, String>}
      Sift.put_roots(P.rootless(src), src, kept, rest, {==}, er)

# LAW: and the names
law put_name:
  for away: Bool
  for +part: Laws.Part
  for +kept: List<&2, W.Source>
  for +rest: List<&2, W.Source>
  for e: {Front.vendored(Laws.part.at(part)) == away : Bool}
  for er: {P.roots.named(kept) == P.roots.named(rest) : List<&2, String>}
  {P.roots.named(Laws.put(away, Laws.source.read(part), kept))
    == List.append(&2, String, P.roots.named.one(Laws.source.whole(part)), P.roots.named(rest))
    : List<&2, String>}

def put_name(away, part, kept, rest, e, er):
  match away:
    case True{}:
      %Equal.sym(List<&2, String>, P.roots.named.one(Laws.source.whole(part)), [], away_name(part, e))
        : {P.roots.named(kept) == List.append(&2, String, _, P.roots.named(rest)) : List<&2, String>}
      er
    case False{}:
      +src = Laws.source.read(part)
      %one_name(part)
        : {P.roots.named(Laws.put(False{}, src, kept))
          == List.append(&2, String, _, P.roots.named(rest)) : List<&2, String>}
      %Equal.sym(List<&2, W.Source>, Laws.put(False{}, src, kept), P.sift.put(P.rootless(src), src, kept),
        kept_put(P.rootless(src), src, kept))
        : {P.roots.named(_) == List.append(&2, String, P.roots.named.one(src), P.roots.named(rest))
          : List<&2, String>}
      Sift.put_named(P.rootless(src), src, kept, rest, {==}, er)

# LAW: the sources read give every root
law reads_roots:
  for ps: List<&2, Laws.Part>
  {P.roots(Laws.reads(ps)) == P.roots(Laws.wholes(ps)) : List<&2, String>}

def reads_roots(ps):
  match ps:
    case []:
      {==}
    case +h <> +t:
      put_root(Front.vendored(Laws.part.at(h)), h, Laws.reads(t), Laws.wholes(t), {==}, reads_roots(t))

# LAW: and every name
law reads_named:
  for ps: List<&2, Laws.Part>
  {P.roots.named(Laws.reads(ps)) == P.roots.named(Laws.wholes(ps)) : List<&2, String>}

def reads_named(ps):
  match ps:
    case []:
      {==}
    case +h <> +t:
      put_name(Front.vendored(Laws.part.at(h)), h, Laws.reads(t), Laws.wholes(t), {==}, reads_named(t))

def Laws.front_steps_same(only, here, ledger, ps, replies, ups):
  M1.step_same(only, here, ledger, Laws.reads(ps), Laws.wholes(ps), replies, ups, reads_roots(ps), reads_named(ps))

# ---------------------------------------------------------------------------
# when the fronts are enough

# LAW: a ledger read as no workspace opens none
law lone_read:
  for rd: WS.Read
  for e: {Front.lone.read(rd) == True{} : Bool}
  {rd == WS.Lone{} : WS.Read}

def lone_read(rd, e):
  match rd:
    case WS.Lone{}:
      {==}
    case WS.Bad{why}:
      Eq.bit.absurd(&2, {WS.Bad{why} == WS.Lone{} : WS.Read}, e)
    case WS.Root{spec}:
      Eq.bit.absurd(&2, {WS.Root{spec} == WS.Lone{} : WS.Read}, e)

def Laws.fronts_only_alone(up, book, e):
  match up:
    case True{}:
      Eq.bit.absurd(&2, {WS.spec.of(Book.text(book)) == WS.Lone{} : WS.Read}, e)
    case False{}:
      lone_read(WS.spec.of(Book.text(book)), e)

def Laws.upgrade_reads_whole_files(_ledger):
  {==}

# ---------------------------------------------------------------------------
# the doctor over the sources read

# the question one answers
def told.ask(told: Laws.Told) -> DW.Ask:
  match told:
    case Laws.Told{ask, _answer}:
      ask
    case Laws.Read{ask, _ps}:
      ask

# and the answer, with the sources in it read so
def answer.of(fronts: Bool, one: Laws.Told) -> DW.Answer:
  match one:
    case Laws.Told{_ask, answer}:
      answer
    case Laws.Read{_ask, ps}:
      Laws.sources(fronts, ps)

# the first of the answers a question has had
def found(ts: List<&2, Laws.Told>, +key: String) -> Maybe<&2, Laws.Told>:
  match ts:
    case []:
      None{}
    case +h <> t:
      Bool.pick(Maybe<&2, Laws.Told>, String.eq(DW.key(told.ask(h)), key), Some{h}, found(t, key))

# that answer as the doctor hears it, with the sources in it read so
def hear(fronts: Bool, got: Maybe<&2, Laws.Told>) -> DW.Heard:
  match got:
    case None{}:
      DW.Open{}
    case Some{one}:
      match one:
        case Laws.Told{_ask, answer}:
          DW.Heard{answer}
        case Laws.Read{_ask, ps}:
          DW.Heard{Laws.sources(fronts, ps)}

law hear_step:
  for hit: Bool
  for +fronts: Bool
  for +one: Laws.Told
  for +rest: Maybe<&2, Laws.Told>
  for +more: DW.Heard
  for e: {more == hear(fronts, rest) : DW.Heard}
  {DW.look.step(hit, answer.of(fronts, one), _u => more)
    == hear(fronts, Bool.pick(Maybe<&2, Laws.Told>, hit, Some{one}, rest)) : DW.Heard}

def hear_step(hit, fronts, one, rest, more, e):
  match hit:
    case True{}:
      match one:
        case Laws.Told{_ask, _answer}:
          {==}
        case Laws.Read{_ask, _ps}:
          {==}
    case False{}:
      e

# LAW: a question is heard as its first answer
law heard_found:
  for +fronts: Bool
  for ts: List<&2, Laws.Told>
  for +key: String
  {DW.look(Laws.told(fronts, ts), key) == hear(fronts, found(ts, key)) : DW.Heard}

def heard_found(fronts, ts, key):
  match ts:
    case []:
      {==}
    case +h <> +t:
      match h:
        case Laws.Told{+ask, +answer}:
          hear_step(String.eq(DW.key(ask), key), fronts, Laws.Told{ask, answer}, found(t, key),
            DW.look(Laws.told(fronts, t), key), heard_found(fronts, t, key))
        case Laws.Read{+ask, +ps}:
          hear_step(String.eq(DW.key(ask), key), fronts, Laws.Read{ask, ps}, found(t, key),
            DW.look(Laws.told(fronts, t), key), heard_found(fronts, t, key))

# LAW: what is read alike of an answer, whichever way the sources in it were
# read, is read alike of a question
law heard_same:
  for -A: Type
  for -f: DW.Heard -> A
  for +ts: List<&2, Laws.Told>
  for +ask: DW.Ask
  for same: @got: Maybe<&2, Laws.Told> -> {f(hear(True{}, got)) == f(hear(False{}, got)) : A}
  {f(DW.heard(Laws.told(True{}, ts), ask)) == f(DW.heard(Laws.told(False{}, ts), ask)) : A}

def heard_same(A, f, ts, ask, same):
  %Equal.sym(DW.Heard, DW.look(Laws.told(True{}, ts), DW.key(ask)), hear(True{}, found(ts, DW.key(ask))),
    heard_found(True{}, ts, DW.key(ask)))
    : {f(_) == f(DW.heard(Laws.told(False{}, ts), ask)) : A}
  %Equal.sym(DW.Heard, DW.look(Laws.told(False{}, ts), DW.key(ask)), hear(False{}, found(ts, DW.key(ask))),
    heard_found(False{}, ts, DW.key(ask)))
    : {f(hear(True{}, found(ts, DW.key(ask)))) == f(_) : A}
  same(found(ts, DW.key(ask)))

# what is read alike of one answer, whichever way the sources in it were read

law open_put_same:
  for got: Maybe<&2, Laws.Told>
  for +ask: DW.Ask
  for +rest: List<&2, DW.Ask>
  {DP.open.put(hear(True{}, got), ask, rest) == DP.open.put(hear(False{}, got), ask, rest) : List<&2, DW.Ask>}

def open_put_same(got, _ask, _rest):
  match got:
    case None{}:
      {==}
    case Some{one}:
      match one:
        case Laws.Told{_a, _answer}:
          {==}
        case Laws.Read{_a, _ps}:
          {==}

law probe_same:
  for got: Maybe<&2, Laws.Told>
  for +name: String
  for +rest: List<&2, DP.Note>
  {DP.probe.heard(hear(True{}, got), name) <> rest == DP.probe.heard(hear(False{}, got), name) <> rest
    : List<&2, DP.Note>}

def probe_same(got, _name, _rest):
  match got:
    case None{}:
      {==}
    case Some{one}:
      match one:
        case Laws.Told{_a, _answer}:
          {==}
        case Laws.Read{_a, _ps}:
          {==}

law name_same:
  for got: Maybe<&2, Laws.Told>
  for +nv: String
  for +hash: String
  for +rest: List<&2, String>
  {List.append(&2, String, DP.name.heard(hear(True{}, got), nv, hash), rest)
    == List.append(&2, String, DP.name.heard(hear(False{}, got), nv, hash), rest) : List<&2, String>}

def name_same(got, _nv, _hash, _rest):
  match got:
    case None{}:
      {==}
    case Some{one}:
      match one:
        case Laws.Told{_a, _answer}:
          {==}
        case Laws.Read{_a, _ps}:
          {==}

# LAW: the questions still open are the same
law open_same:
  for asks: List<&2, DW.Ask>
  for +ts: List<&2, Laws.Told>
  {DP.open(asks, Laws.told(True{}, ts)) == DP.open(asks, Laws.told(False{}, ts)) : List<&2, DW.Ask>}

def open_same(asks, ts):
  match asks:
    case []:
      {==}
    case +h <> +t:
      %open_same(t, ts)
        : {DP.open(h <> t, Laws.told(True{}, ts))
          == DP.open.put(DW.heard(Laws.told(False{}, ts), h), h, _) : List<&2, DW.Ask>}
      heard_same(List<&2, DW.Ask>, got => DP.open.put(got, h, DP.open(t, Laws.told(True{}, ts))), ts, h,
        got => open_put_same(got, h, DP.open(t, Laws.told(True{}, ts))))

# LAW: every program's line is the same
law probes_same:
  for ns: List<&2, String>
  for +ts: List<&2, Laws.Told>
  {DP.probes(ns, Laws.told(True{}, ts)) == DP.probes(ns, Laws.told(False{}, ts)) : List<&2, DP.Note>}

def probes_same(ns, ts):
  match ns:
    case []:
      {==}
    case +h <> +t:
      %probes_same(t, ts)
        : {DP.probes(h <> t, Laws.told(True{}, ts))
          == DP.probe.heard(DW.heard(Laws.told(False{}, ts), DW.Probe{h}), h) <> _ : List<&2, DP.Note>}
      heard_same(List<&2, DP.Note>, got => DP.probe.heard(got, h) <> DP.probes(t, Laws.told(True{}, ts)), ts,
        DW.Probe{h}, got => probe_same(got, h, DP.probes(t, Laws.told(True{}, ts))))

# LAW: and every name's file is judged the same
law names_wrong_same:
  for ns: List<&2, L.Name>
  for +ts: List<&2, Laws.Told>
  {DP.names.wrong(ns, Laws.told(True{}, ts)) == DP.names.wrong(ns, Laws.told(False{}, ts)) : List<&2, String>}

def names_wrong_same(ns, ts):
  match ns:
    case []:
      {==}
    case L.Name{+nv, +hash} <> +t:
      %names_wrong_same(t, ts)
        : {DP.names.wrong(L.Name{nv, hash} <> t, Laws.told(True{}, ts))
          == List.append(&2, String, DP.name.heard(DW.heard(Laws.told(False{}, ts), DW.Name{nv}), nv, hash), _)
          : List<&2, String>}
      heard_same(List<&2, String>,
        got => List.append(&2, String, DP.name.heard(got, nv, hash), DP.names.wrong(t, Laws.told(True{}, ts))),
        ts, DW.Name{nv}, got => name_same(got, nv, hash, DP.names.wrong(t, Laws.told(True{}, ts))))

# LAW: the trees the lock check is given are the same
law trees_same:
  for ts: List<&2, Laws.Told>
  {DP.trees(Laws.told(True{}, ts)) == DP.trees(Laws.told(False{}, ts)) : List<&2, W.Reply>}

def trees_same(ts):
  match ts:
    case []:
      {==}
    case +h <> +t:
      match h:
        case Laws.Told{+ask, +answer}:
          Equal.cong(List<&2, W.Reply>, List<&2, W.Reply>, rest => DP.tree.reply(ask, answer, rest),
            DP.trees(Laws.told(True{}, t)), DP.trees(Laws.told(False{}, t)), trees_same(t))
        case Laws.Read{ask, _ps}:
          match ask:
            case DW.Probe{_name}:
              trees_same(t)
            case DW.Lib{_dir}:
              trees_same(t)
            case DW.Sources{}:
              trees_same(t)
            case DW.Tree{_ask}:
              trees_same(t)
            case DW.Name{_nv}:
              trees_same(t)

# LAW: and so are the names' files
law held_same:
  for ts: List<&2, Laws.Told>
  {DP.held(Laws.told(True{}, ts)) == DP.held(Laws.told(False{}, ts)) : List<&2, W.Reply>}

def held_same(ts):
  match ts:
    case []:
      {==}
    case +h <> +t:
      match h:
        case Laws.Told{+ask, +answer}:
          Equal.cong(List<&2, W.Reply>, List<&2, W.Reply>, rest => DP.name.reply(ask, answer, rest),
            DP.held(Laws.told(True{}, t)), DP.held(Laws.told(False{}, t)), held_same(t))
        case Laws.Read{ask, _ps}:
          match ask:
            case DW.Probe{_name}:
              held_same(t)
            case DW.Lib{_dir}:
              held_same(t)
            case DW.Sources{}:
              held_same(t)
            case DW.Tree{_ask}:
              held_same(t)
            case DW.Name{_nv}:
              held_same(t)

# what the lock check answers the lock planner with
def answers(lock: Maybe<&2, String>, +rs: List<&2, DW.Reply>) -> List<&2, W.Reply>:
  List.append(&2, W.Reply, DP.trees(rs), W.Reply{W.Lock{}, W.Locked{DP.lock.text(lock)}} <> DP.held(rs))

# LAW: the lock check answers the same
law answers_same:
  for +lock: Maybe<&2, String>
  for +ts: List<&2, Laws.Told>
  {answers(lock, Laws.told(True{}, ts)) == answers(lock, Laws.told(False{}, ts)) : List<&2, W.Reply>}

def answers_same(lock, ts):
  +ask : W.Reply = W.Reply{W.Lock{}, W.Locked{DP.lock.text(lock)}}
  %trees_same(ts)
    : {answers(lock, Laws.told(True{}, ts))
      == List.append(&2, W.Reply, _, ask <> DP.held(Laws.told(False{}, ts))) : List<&2, W.Reply>}
  Equal.cong(List<&2, W.Reply>, List<&2, W.Reply>,
    hs => List.append(&2, W.Reply, DP.trees(Laws.told(True{}, ts)), ask <> hs),
    DP.held(Laws.told(True{}, ts)), DP.held(Laws.told(False{}, ts)), held_same(ts))

# LAW: the sources sifted out of the ones read give the roots of the whole
# ones sifted
law sifted_roots:
  for +ps: List<&2, Laws.Part>
  {P.roots(P.sift(Laws.reads(ps))) == P.roots(P.sift(Laws.wholes(ps))) : List<&2, String>}

def sifted_roots(ps):
  Equal.trans(List<&2, String>, P.roots(P.sift(Laws.reads(ps))), P.roots(Laws.reads(ps)),
    P.roots(P.sift(Laws.wholes(ps))), Sift.sift_roots(Laws.reads(ps)),
    Equal.trans(List<&2, String>, P.roots(Laws.reads(ps)), P.roots(Laws.wholes(ps)),
      P.roots(P.sift(Laws.wholes(ps))), reads_roots(ps),
      Equal.sym(List<&2, String>, P.roots(P.sift(Laws.wholes(ps))), P.roots(Laws.wholes(ps)),
        Sift.sift_roots(Laws.wholes(ps)))))

# LAW: and the names
law sifted_named:
  for +ps: List<&2, Laws.Part>
  {P.roots.named(P.sift(Laws.reads(ps))) == P.roots.named(P.sift(Laws.wholes(ps))) : List<&2, String>}

def sifted_named(ps):
  Equal.trans(List<&2, String>, P.roots.named(P.sift(Laws.reads(ps))), P.roots.named(Laws.reads(ps)),
    P.roots.named(P.sift(Laws.wholes(ps))), Sift.sift_named(Laws.reads(ps)),
    Equal.trans(List<&2, String>, P.roots.named(Laws.reads(ps)), P.roots.named(Laws.wholes(ps)),
      P.roots.named(P.sift(Laws.wholes(ps))), reads_named(ps),
      Equal.sym(List<&2, String>, P.roots.named(P.sift(Laws.wholes(ps))), P.roots.named(Laws.wholes(ps)),
        Sift.sift_named(Laws.wholes(ps)))))

# the World the lock check puts to the lock planner, over some answers
def checking(ledger: Maybe<&2, Book.Book>, fs: List<&2, W.Source>, rs: List<&2, W.Reply>) -> W.World:
  M1.plain("", "", ledger, P.sift(fs), rs, [])

# LAW: the lock check asks the same over the sources read
law asked_same:
  for got: Maybe<&2, Laws.Told>
  for +ledger: Maybe<&2, Book.Book>
  for +lock: Maybe<&2, String>
  for +rs: List<&2, DW.Reply>
  {DP.trees.heard(hear(True{}, got), ledger, lock, rs) == DP.trees.heard(hear(False{}, got), ledger, lock, rs)
    : List<&2, DW.Ask>}

def asked_same(got, ledger, lock, rs):
  match got:
    case None{}:
      {==}
    case Some{one}:
      match one:
        case Laws.Told{_a, _answer}:
          {==}
        case Laws.Read{_a, +ps}:
          +as = answers(lock, rs)
          +w1 = checking(ledger, Laws.reads(ps), as)
          +w2 = checking(ledger, Laws.wholes(ps), as)
          %M1.wants_plain("", "", ledger, P.sift(Laws.reads(ps)), P.sift(Laws.wholes(ps)), as, [],
            sifted_roots(ps), sifted_named(ps))
            : {DP.trees.world(w1)
              == List.append(&2, DW.Ask, DP.trees.asked(_), DP.names.asked(P.wants.names(w2))) : List<&2, DW.Ask>}
          Equal.cong(List<&2, W.Ask>, List<&2, DW.Ask>,
            ns => List.append(&2, DW.Ask, DP.trees.asked(P.wants(w1)), DP.names.asked(ns)),
            P.wants.names(w1), P.wants.names(w2),
            M1.names_plain("", "", ledger, P.sift(Laws.reads(ps)), P.sift(Laws.wholes(ps)), as, [],
              sifted_roots(ps), sifted_named(ps)))

# LAW: so the doctor's questions are the same
law wants_same:
  for +cc: String
  for +lib: String
  for +ledger: Maybe<&2, Book.Book>
  for lock: Maybe<&2, String>
  for +ts: List<&2, Laws.Told>
  {DP.wants(DW.World{cc, lib, ledger, lock, Laws.told(True{}, ts)})
    == DP.wants(DW.World{cc, lib, ledger, lock, Laws.told(False{}, ts)}) : List<&2, DW.Ask>}

# LAW: over any answers read, the lock check's questions follow them alone
law trees_heard_same:
  for got: DW.Heard
  for +ledger: Maybe<&2, Book.Book>
  for +lock: Maybe<&2, String>
  for +ts: List<&2, Laws.Told>
  {DP.trees.heard(got, ledger, lock, Laws.told(True{}, ts))
    == DP.trees.heard(got, ledger, lock, Laws.told(False{}, ts)) : List<&2, DW.Ask>}

def trees_heard_same(got, ledger, lock, ts):
  match got:
    case DW.Open{}:
      {==}
    case DW.Heard{answer}:
      match answer:
        case DW.Printed{_ok, _text}:
          {==}
        case DW.Laid{_manifest, _srcs}:
          {==}
        case DW.Away{}:
          {==}
        case DW.Held{_got}:
          {==}
        case DW.Listed{listing}:
          match listing:
            case W.Unlisted{_why}:
              {==}
            case W.Listed{+fs}:
              Equal.cong(List<&2, W.Reply>, List<&2, DW.Ask>,
                rs => DP.trees.world(checking(ledger, fs, rs)),
                answers(lock, Laws.told(True{}, ts)), answers(lock, Laws.told(False{}, ts)),
                answers_same(lock, ts))

# LAW: the lock check asks the same
law trees_of_same:
  for lock: Maybe<&2, String>
  for +ledger: Maybe<&2, Book.Book>
  for +held: Maybe<&2, String>
  for +ts: List<&2, Laws.Told>
  {DP.trees.of(ledger, lock, held, Laws.told(True{}, ts))
    == DP.trees.of(ledger, lock, held, Laws.told(False{}, ts)) : List<&2, DW.Ask>}

def trees_of_same(lock, ledger, held, ts):
  match lock:
    case None{}:
      {==}
    case Some{_text}:
      Equal.trans(List<&2, DW.Ask>,
        DP.trees.heard(DW.heard(Laws.told(True{}, ts), DW.Sources{}), ledger, held, Laws.told(True{}, ts)),
        DP.trees.heard(DW.heard(Laws.told(True{}, ts), DW.Sources{}), ledger, held, Laws.told(False{}, ts)),
        DP.trees.heard(DW.heard(Laws.told(False{}, ts), DW.Sources{}), ledger, held, Laws.told(False{}, ts)),
        trees_heard_same(DW.heard(Laws.told(True{}, ts), DW.Sources{}), ledger, held, ts),
        heard_same(List<&2, DW.Ask>, got => DP.trees.heard(got, ledger, held, Laws.told(False{}, ts)), ts,
          DW.Sources{}, got => asked_same(got, ledger, held, Laws.told(False{}, ts))))

def wants_same(cc, lib, ledger, lock, ts):
  +lk = lock
  +own = DP.asks.of(DP.ledger.seen(DW.read.of(ledger)), cc, lib, lk)
  +asks = List.append(&2, DW.Ask, own, DP.trees.of(ledger, lk, lk, Laws.told(False{}, ts)))
  %Equal.sym(List<&2, DW.Ask>, DP.trees.of(ledger, lk, lk, Laws.told(True{}, ts)),
    DP.trees.of(ledger, lk, lk, Laws.told(False{}, ts)), trees_of_same(lk, ledger, lk, ts))
    : {DP.open(List.append(&2, DW.Ask, own, _), Laws.told(True{}, ts))
      == DP.open(asks, Laws.told(False{}, ts)) : List<&2, DW.Ask>}
  open_same(asks, ts)

# LAW: the drift report reads the sources by what they import
law report_same:
  for got: Maybe<&2, Laws.Told>
  for +ds: List<&2, M.Dep>
  {DP.sources.notes(hear(True{}, got), ds) == DP.sources.notes(hear(False{}, got), ds) : List<&2, DP.Note>}

def report_same(got, ds):
  match got:
    case None{}:
      {==}
    case Some{one}:
      match one:
        case Laws.Told{_a, _answer}:
          {==}
        case Laws.Read{_a, +ps}:
          %reads_roots(ps)
            : {DP.listing.notes(W.Listed{Laws.reads(ps)}, ds)
              == (+hs = DP.once(List.append(&2, String, _, P.roots.named(Laws.wholes(ps))))
                DP.drift.notes(hs, DP.drift(hs, ds))) : List<&2, DP.Note>}
          Equal.cong(List<&2, String>, List<&2, DP.Note>,
            ns => (
              +hs = DP.once(List.append(&2, String, P.roots(Laws.reads(ps)), ns))
              DP.drift.notes(hs, DP.drift(hs, ds))),
            P.roots.named(Laws.reads(ps)), P.roots.named(Laws.wholes(ps)), reads_named(ps))

# LAW: and so does the report over a ledger
law imports_same:
  for ledger: M.Read
  for +ts: List<&2, Laws.Told>
  {DP.imports.notes(ledger, DW.heard(Laws.told(True{}, ts), DW.Sources{}))
    == DP.imports.notes(ledger, DW.heard(Laws.told(False{}, ts), DW.Sources{})) : List<&2, DP.Note>}

def imports_same(ledger, ts):
  match ledger:
    case M.Bad{_why}:
      {==}
    case M.Good{+m}:
      heard_same(List<&2, DP.Note>, got => DP.sources.notes(got, DP.deps.of(m)), ts, DW.Sources{},
        got => report_same(got, DP.deps.of(m)))

# LAW: the library's line is the same
law lib_same:
  for +dir: String
  for +want: List<&2, String>
  for +ns: List<&2, L.Name>
  for +ts: List<&2, Laws.Told>
  {DP.lib.note(dir, want, ns, Laws.told(True{}, ts)) == DP.lib.note(dir, want, ns, Laws.told(False{}, ts))
    : DP.Note}

# LAW: the names under the library are the same
law have_same:
  for got: Maybe<&2, Laws.Told>
  {DP.lib.have(hear(True{}, got)) == DP.lib.have(hear(False{}, got)) : List<&2, String>}

def have_same(got):
  match got:
    case None{}:
      {==}
    case Some{one}:
      match one:
        case Laws.Told{_a, _answer}:
          {==}
        case Laws.Read{_a, _ps}:
          {==}

# the library's line, from what is there and what is wrong
def lib.line(
  +dir: String,
  +want: List<&2, String>,
  +ns: List<&2, L.Name>,
  have: List<&2, String>,
  +bad: List<&2, String>
) -> DP.Note:
  +gone = DP.missing(want, have)
  DP.lib.said(Bool.and(List.is_empty(&2, String, gone), List.is_empty(&2, String, bad)), dir,
    List.length(&2, String, want), List.length(&2, L.Name, ns), gone, bad)

def lib_same(dir, want, ns, ts):
  %names_wrong_same(ns, ts)
    : {DP.lib.note(dir, want, ns, Laws.told(True{}, ts))
      == lib.line(dir, want, ns, DP.lib.have(DW.heard(Laws.told(False{}, ts), DW.Lib{dir})), _) : DP.Note}
  %heard_same(List<&2, String>, got => DP.lib.have(got), ts, DW.Lib{dir}, got => have_same(got))
    : {DP.lib.note(dir, want, ns, Laws.told(True{}, ts))
      == lib.line(dir, want, ns, _, DP.names.wrong(ns, Laws.told(True{}, ts))) : DP.Note}
  {==}

# the check over the sources git listed, whatever the lock planner is answered
# with
def check.listing(
  listing: W.Listing,
  ledger: Maybe<&2, Book.Book>,
  rs: List<&2, W.Reply>,
  +text: String
) -> List<&2, DP.Note>:
  match listing:
    case W.Unlisted{_why}:
      []
    case W.Listed{fs}:
      +lw = checking(ledger, fs, rs)
      [DP.fresh.away(P.wants(lw), lw, text)]

# and over the sources as they were heard
def check(got: DW.Heard, ledger: Maybe<&2, Book.Book>, rs: List<&2, W.Reply>, +text: String) -> List<&2, DP.Note>:
  match got:
    case DW.Open{}:
      []
    case DW.Heard{answer}:
      match answer:
        case DW.Listed{listing}:
          check.listing(listing, ledger, rs, text)
        case _:
          []

# LAW: that is the check doctor makes
law check_is:
  for got: DW.Heard
  for +cc: String
  for +lib: String
  for +ledger: Maybe<&2, Book.Book>
  for +lock: Maybe<&2, String>
  for +rs: List<&2, DW.Reply>
  for +text: String
  {DP.fresh.heard(got, DW.World{cc, lib, ledger, lock, rs}, text) == check(got, ledger, answers(lock, rs), text)
    : List<&2, DP.Note>}

def check_is(got, _cc, _lib, _ledger, _lock, _rs, _text):
  match got:
    case DW.Open{}:
      {==}
    case DW.Heard{answer}:
      match answer:
        case DW.Printed{_ok, _said}:
          {==}
        case DW.Laid{_manifest, _srcs}:
          {==}
        case DW.Away{}:
          {==}
        case DW.Held{_got}:
          {==}
        case DW.Listed{listing}:
          match listing:
            case W.Unlisted{_why}:
              {==}
            case W.Listed{_fs}:
              {==}

# LAW: once no package is left to ask about, the lock check says the same
law named_same:
  for asks: List<&2, W.Ask>
  for +w1: W.World
  for +w2: W.World
  for +text: String
  for e: {P.decide(W.inputs(w1)) == P.decide(W.inputs(w2)) : P.Doc}
  {DP.fresh.named(asks, w1, text) == DP.fresh.named(asks, w2, text) : DP.Note}

def named_same(asks, w1, w2, text, e):
  match asks:
    case []:
      Equal.cong(P.Doc, DP.Note, doc => DP.fresh.doc(doc, text), P.decide(W.inputs(w1)), P.decide(W.inputs(w2)), e)
    case _h <> _t:
      {==}

# LAW: and whatever is left
law away_same:
  for asks: List<&2, W.Ask>
  for +w1: W.World
  for +w2: W.World
  for +text: String
  for en: {P.wants.names(w1) == P.wants.names(w2) : List<&2, W.Ask>}
  for ed: {P.decide(W.inputs(w1)) == P.decide(W.inputs(w2)) : P.Doc}
  {DP.fresh.away(asks, w1, text) == DP.fresh.away(asks, w2, text) : DP.Note}

def away_same(asks, w1, w2, text, en, ed):
  match asks:
    case []:
      %en
        : {DP.fresh.named(P.wants.names(w1), w1, text) == DP.fresh.named(_, w2, text) : DP.Note}
      named_same(P.wants.names(w1), w1, w2, text, ed)
    case _h <> _t:
      {==}

# LAW: the lock check says the same over the sources read
law check_same:
  for got: Maybe<&2, Laws.Told>
  for +ledger: Maybe<&2, Book.Book>
  for +rs: List<&2, W.Reply>
  for +text: String
  {check(hear(True{}, got), ledger, rs, text) == check(hear(False{}, got), ledger, rs, text) : List<&2, DP.Note>}

def check_same(got, ledger, rs, text):
  match got:
    case None{}:
      {==}
    case Some{one}:
      match one:
        case Laws.Told{_a, _answer}:
          {==}
        case Laws.Read{_a, +ps}:
          +w1 = checking(ledger, Laws.reads(ps), rs)
          +w2 = checking(ledger, Laws.wholes(ps), rs)
          %M1.wants_plain("", "", ledger, P.sift(Laws.reads(ps)), P.sift(Laws.wholes(ps)), rs, [],
            sifted_roots(ps), sifted_named(ps))
            : {[DP.fresh.away(P.wants(w1), w1, text)] == [DP.fresh.away(_, w2, text)] : List<&2, DP.Note>}
          Equal.cong(DP.Note, List<&2, DP.Note>, note => [note],
            DP.fresh.away(P.wants(w1), w1, text), DP.fresh.away(P.wants(w1), w2, text),
            away_same(P.wants(w1), w1, w2, text,
              M1.names_plain("", "", ledger, P.sift(Laws.reads(ps)), P.sift(Laws.wholes(ps)), rs, [],
                sifted_roots(ps), sifted_named(ps)),
              M1.decide_plain("", "", ledger, P.sift(Laws.reads(ps)), P.sift(Laws.wholes(ps)), rs, [],
                sifted_roots(ps), sifted_named(ps))))

# LAW: so the check over a lock says the same
law checked_same:
  for lock: Maybe<&2, String>
  for +cc: String
  for +lib: String
  for +ledger: Maybe<&2, Book.Book>
  for +held: Maybe<&2, String>
  for +ts: List<&2, Laws.Told>
  {DP.fresh.notes(lock, DW.World{cc, lib, ledger, held, Laws.told(True{}, ts)})
    == DP.fresh.notes(lock, DW.World{cc, lib, ledger, held, Laws.told(False{}, ts)}) : List<&2, DP.Note>}

def checked_same(lock, cc, lib, ledger, held, ts):
  match lock:
    case None{}:
      {==}
    case Some{+text}:
      +g1 = DW.heard(Laws.told(True{}, ts), DW.Sources{})
      +g2 = DW.heard(Laws.told(False{}, ts), DW.Sources{})
      %Equal.sym(List<&2, DP.Note>,
        DP.fresh.heard(g1, DW.World{cc, lib, ledger, held, Laws.told(True{}, ts)}, text),
        check(g1, ledger, answers(held, Laws.told(True{}, ts)), text),
        check_is(g1, cc, lib, ledger, held, Laws.told(True{}, ts), text))
        : {_ == DP.fresh.heard(g2, DW.World{cc, lib, ledger, held, Laws.told(False{}, ts)}, text)
          : List<&2, DP.Note>}
      %Equal.sym(List<&2, DP.Note>,
        DP.fresh.heard(g2, DW.World{cc, lib, ledger, held, Laws.told(False{}, ts)}, text),
        check(g2, ledger, answers(held, Laws.told(False{}, ts)), text),
        check_is(g2, cc, lib, ledger, held, Laws.told(False{}, ts), text))
        : {check(g1, ledger, answers(held, Laws.told(True{}, ts)), text) == _ : List<&2, DP.Note>}
      %answers_same(held, ts)
        : {check(g1, ledger, answers(held, Laws.told(True{}, ts)), text) == check(g2, ledger, _, text)
          : List<&2, DP.Note>}
      heard_same(List<&2, DP.Note>, got => check(got, ledger, answers(held, Laws.told(True{}, ts)), text), ts,
        DW.Sources{}, got => check_same(got, ledger, answers(held, Laws.told(True{}, ts)), text))

# LAW: and so is the report
law plan_same:
  for +cc: String
  for +lib: String
  for +ledger: Maybe<&2, Book.Book>
  for +lock: Maybe<&2, String>
  for +ts: List<&2, Laws.Told>
  {DP.plan(DW.World{cc, lib, ledger, lock, Laws.told(True{}, ts)})
    == DP.plan(DW.World{cc, lib, ledger, lock, Laws.told(False{}, ts)}) : P.Plan}

# the report's lines, from the ones that read an answer
def lines(
  +ledger: M.Read,
  +lk: DP.Locked,
  +progs: List<&2, DP.Note>,
  libs: DP.Note,
  cs: List<&2, DP.Note>,
  drift: List<&2, DP.Note>
) -> P.Plan:
  DP.plan.notes(List.append(&2, DP.Note,
    List.append(&2, DP.Note, DP.self.note() <> progs,
      List.append(&2, DP.Note,
        [DP.ledger.note(ledger), DP.lock.note(DP.deps.count(ledger), lk), libs], cs)), drift))

def plan_same(cc, lib, ledger, lock, ts):
  +led = DP.ledger.seen(DW.read.of(ledger))
  +lk = DP.locked.of(lock)
  +hs = DP.locked.hashes(lk)
  +ns = DP.lock.names(lock)
  +dir = DP.lib.at(lib)
  +r1 = Laws.told(True{}, ts)
  +r2 = Laws.told(False{}, ts)
  +w1 : DW.World = DW.World{cc, lib, ledger, lock, r1}
  +w2 : DW.World = DW.World{cc, lib, ledger, lock, r2}
  %probes_same(DP.programs(cc), ts)
    : {DP.plan(w1)
      == lines(led, lk, _, DP.lib.note(dir, hs, ns, r2), DP.checked(w2),
        DP.imports.notes(led, DW.heard(r2, DW.Sources{}))) : P.Plan}
  %lib_same(dir, hs, ns, ts)
    : {DP.plan(w1)
      == lines(led, lk, DP.probes(DP.programs(cc), r1), _, DP.checked(w2),
        DP.imports.notes(led, DW.heard(r2, DW.Sources{}))) : P.Plan}
  %checked_same(lock, cc, lib, ledger, lock, ts)
    : {DP.plan(w1)
      == lines(led, lk, DP.probes(DP.programs(cc), r1), DP.lib.note(dir, hs, ns, r1), _,
        DP.imports.notes(led, DW.heard(r2, DW.Sources{}))) : P.Plan}
  %imports_same(led, ts)
    : {DP.plan(w1)
      == lines(led, lk, DP.probes(DP.programs(cc), r1), DP.lib.note(dir, hs, ns, r1), DP.checked(w1), _) : P.Plan}
  {==}

def Laws.doctor_front_steps_same(cc, lib, ledger, lock, ts):
  +w1 : DW.World = DW.World{cc, lib, ledger, lock, Laws.told(True{}, ts)}
  +w2 : DW.World = DW.World{cc, lib, ledger, lock, Laws.told(False{}, ts)}
  %wants_same(cc, lib, ledger, lock, ts)
    : {DP.step.asks(DP.wants(w1), _u => DP.plan(w1)) == DP.step.asks(_, _u => DP.plan(w2)) : DP.Step}
  Equal.cong(P.Plan, DP.Step, pl => DP.step.asks(DP.wants(w1), _u => pl), DP.plan(w1), DP.plan(w2),
    plan_same(cc, lib, ledger, lock, ts))
