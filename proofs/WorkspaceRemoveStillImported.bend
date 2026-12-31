# proofs of laws/WorkspaceRemoveStillImported.bend
import Base
import ../src/check/eq.bend as Eq
import ../src/check/str.bend as Str
import ../src/lock/plan.bend as P
import ../src/lock/world.bend as W
import ../src/lock/book.bend as Book
import ../src/relock/relock.bend as R
import ../src/doctor/plan.bend as DP
import ../src/remove/plan.bend as RP
import ../src/remove/relock.bend as RR
import ../src/ws/joint.bend as J
import ../src/ws/doctor.bend as Doc
import ../src/ws/still.bend as Still
import ../src/ws/relock.bend as Rel
import ../src/ws/rounds.bend as Rd
import ../laws/WorkspaceRemoveStillImported.bend as Laws
import ./DoctorReportsDrift.bend as D

def Laws.still_removed(_was, _now, _rel):
  {==}

def Laws.still_doctor_counts(_hs, _ds, _nvs):
  {==}

def Laws.still_few(_a, _b, _c):
  {==}

def Laws.still_many(_a, _b, _c, _d, _tl):
  {==}

def Laws.still_over_both(_at0, _rel, _book, _fs, _listing, _lock, _rw):
  {==}

# ---------------------------------------------------------------------------
# a file that imports something removed is reported

# LAW: a name other than the one asked about, kept or not, does not change
# whether it is held
law held_other:
  for b: Bool
  for +hd: String
  for +rest: List<&2, String>
  for +item: String
  for +e: {String.eq(hd, item) == False{} : Bool}
  {DP.has(Still.among.put(b, hd, rest), item) == DP.has(rest, item) : Bool}

def held_other(b, hd, rest, item, e):
  match b:
    case False{}:
      {==}
    case True{}:
      %Equal.sym(Bool, String.eq(hd, item), False{}, e)
        : {DP.has.step(_, _u => DP.has(rest, item)) == DP.has(rest, item) : Bool}
      {==}

# LAW: among the imports, a name removed is held as it was, with whether the
# head is it given as `b`
law among_step:
  for b: Bool
  for +hd: String
  for +tl: List<&2, String>
  for +hs: List<&2, String>
  for +item: String
  for +e: {String.eq(hd, item) == b : Bool}
  for +imp: {DP.has(hs, item) == True{} : Bool}
  for ih: {DP.has(Still.among(tl, hs), item) == DP.has(tl, item) : Bool}
  {DP.has(Still.among(hd <> tl, hs), item) == DP.has.step(b, _u => DP.has(tl, item)) : Bool}

def among_step(b, hd, tl, hs, item, e, imp, ih):
  match b:
    case True{}:
      %Equal.sym(String, hd, item, Str.string_eq_true(hd, item, e))
        : {DP.has(Still.among.put(DP.has(hs, _), _, Still.among(tl, hs)), item) == True{} : Bool}
      %Equal.sym(Bool, DP.has(hs, item), True{}, imp)
        : {DP.has(Still.among.put(_, item, Still.among(tl, hs)), item) == True{} : Bool}
      %Equal.sym(Bool, String.eq(item, item), True{}, Eq.string_eq_self(item))
        : {DP.has.step(_, _u => DP.has(Still.among(tl, hs), item)) == True{} : Bool}
      {==}
    case False{}:
      Equal.trans(Bool, DP.has(Still.among(hd <> tl, hs), item), DP.has(Still.among(tl, hs), item),
        DP.has(tl, item), held_other(DP.has(hs, hd), hd, Still.among(tl, hs), item, e), ih)

# LAW: so it is held by what is found exactly when it is removed
law among_has:
  for removed: List<&2, String>
  for +hs: List<&2, String>
  for +item: String
  for +imp: {DP.has(hs, item) == True{} : Bool}
  {DP.has(Still.among(removed, hs), item) == DP.has(removed, item) : Bool}

def among_has(removed, hs, item, imp):
  match removed:
    case []:
      {==}
    case +hd <> +tl:
      among_step(String.eq(hd, item), hd, tl, hs, item, {==}, imp, among_has(tl, hs, item, imp))

# LAW: and a list that holds a name is not empty
law held_some:
  for ss: List<&2, String>
  for +item: String
  for r: {DP.has(ss, item) == True{} : Bool}
  {List.is_empty(&2, String, ss) == False{} : Bool}

def held_some(ss, item, r):
  match ss:
    case []:
      Eq.bit.absurd(&2, {List.is_empty(&2, String, []) == False{} : Bool}, r)
    case _hd <> _tl:
      {==}

# LAW: a file that found something has a line
law said_line:
  for found: List<&2, String>
  for +at: String
  for +ledger: String
  for r: {List.is_empty(&2, String, found) == False{} : Bool}
  {List.is_empty(&2, String, Still.said(found, at, ledger)) == False{} : Bool}

def said_line(found, at, ledger, r):
  match found:
    case []:
      Eq.bit.absurd2(&2, {List.is_empty(&2, String, Still.said([], at, ledger)) == False{} : Bool}, r)
    case _hd <> _tl:
      {==}

# LAW: lines ahead of others are not lost
law append_left:
  for a: List<&2, String>
  for b: List<&2, String>
  for r: {List.is_empty(&2, String, a) == False{} : Bool}
  {List.is_empty(&2, String, List.append(&2, String, a, b)) == False{} : Bool}

def append_left(a, b, r):
  match a:
    case []:
      Eq.bit.absurd2(&2, {List.is_empty(&2, String, List.append(&2, String, [], b)) == False{} : Bool}, r)
    case _hd <> _tl:
      {==}

# LAW: nor lines behind others
law append_right:
  for a: List<&2, String>
  for b: List<&2, String>
  for r: {List.is_empty(&2, String, b) == False{} : Bool}
  {List.is_empty(&2, String, List.append(&2, String, a, b)) == False{} : Bool}

def append_right(a, _b, r):
  match a:
    case []:
      r
    case _hd <> _tl:
      {==}

# LAW: a file kept or not, lines behind it stay
law put_behind:
  for b: Bool
  for +src: W.Source
  for +rest: List<&2, W.Source>
  for +removed: List<&2, String>
  for +ledger: String
  for r: {List.is_empty(&2, String, Still.lines(rest, removed, ledger)) == False{} : Bool}
  {List.is_empty(&2, String, Still.lines(Doc.own.put(b, src, rest), removed, ledger)) == False{} : Bool}

def put_behind(b, src, rest, removed, ledger, r):
  match b:
    case True{}:
      append_right(Still.one(src, removed, ledger), Still.lines(rest, removed, ledger), r)
    case False{}:
      r

# LAW: an own file that imports something removed has a line, wherever it is
law listed_line:
  for pre: List<&2, W.Source>
  for +rel: List<&2, String>
  for +dirs: List<&2, List<&2, String>>
  for +at: String
  for +text: String
  for +post: List<&2, W.Source>
  for +removed: List<&2, String>
  for +ledger: String
  for +own: {Doc.own.at(rel, dirs, at) == True{} : Bool}
  for +r: {List.is_empty(&2, String, Still.among(removed, DP.imports([W.Source{at, text}]))) == False{} : Bool}
  {List.is_empty(&2, String, Still.lines(
    Doc.own.files(rel, dirs, List.append(&2, W.Source, pre, W.Source{at, text} <> post)),
    removed, ledger)) == False{} : Bool}

def listed_line(pre, rel, dirs, at, text, post, removed, ledger, own, r):
  match pre:
    case []:
      %Equal.sym(Bool, Doc.own.at(rel, dirs, at), True{}, own)
        : {List.is_empty(&2, String, Still.lines(
          Doc.own.put(_, W.Source{at, text}, Doc.own.files(rel, dirs, post)), removed, ledger)) == False{} : Bool}
      append_left(Still.one(W.Source{at, text}, removed, ledger),
        Still.lines(Doc.own.files(rel, dirs, post), removed, ledger),
        said_line(Still.among(removed, DP.imports([W.Source{at, text}])), at, ledger, r))
    case W.Source{+a, +t} <> +tl:
      put_behind(Doc.own.at(rel, dirs, a), W.Source{a, t},
        Doc.own.files(rel, dirs, List.append(&2, W.Source, tl, W.Source{at, text} <> post)),
        removed, ledger, listed_line(tl, rel, dirs, at, text, post, removed, ledger, own, r))

def Laws.still_file(was, now, rel, pre, at, text, post, item, own, imp, out):
  listed_line(pre, rel, Still.dirs(now), at, text, post, Still.gone(was, now, rel), J.ledger.at(rel), own,
    held_some(Still.among(Still.gone(was, now, rel), DP.imports([W.Source{at, text}])), item,
      Equal.trans(Bool, DP.has(Still.among(Still.gone(was, now, rel), DP.imports([W.Source{at, text}])), item),
        DP.has(Still.gone(was, now, rel), item), True{},
        among_has(Still.gone(was, now, rel), DP.imports([W.Source{at, text}]), item, imp), out)))

# ---------------------------------------------------------------------------
# what only other packages import

# LAW: a file with nothing removed among its imports has no line
law said_none:
  for found: List<&2, String>
  for +at: String
  for +ledger: String
  for r: {List.is_empty(&2, String, found) == True{} : Bool}
  {Still.said(found, at, ledger) == [] : List<&2, String>}

def said_none(found, at, ledger, r):
  match found:
    case []:
      {==}
    case hd <> tl:
      Eq.bit.absurd(&2, {Still.said(hd <> tl, at, ledger) == [] : List<&2, String>}, r)

# LAW: a file that is not the package's own, or has nothing to say, adds no
# line, with which it is given as `b`
law clean_put:
  for b: Bool
  for +src: W.Source
  for +rest: List<&2, W.Source>
  for +removed: List<&2, String>
  for +ledger: String
  for quiet: {Bool.or(Bool.not(b), List.is_empty(&2, String,
    Still.among(removed, DP.imports([src])))) == True{} : Bool}
  for ih: {Still.lines(rest, removed, ledger) == [] : List<&2, String>}
  {Still.lines(Doc.own.put(b, src, rest), removed, ledger) == [] : List<&2, String>}

def clean_put(b, src, rest, removed, ledger, quiet, ih):
  match b:
    case False{}:
      ih
    case True{}:
      match src:
        case W.Source{+at, +text}:
          %Equal.sym(List<&2, String>, Still.said(Still.among(removed, DP.imports([W.Source{at, text}])), at, ledger),
            [], said_none(Still.among(removed, DP.imports([W.Source{at, text}])), at, ledger, quiet))
            : {List.append(&2, String, _, Still.lines(rest, removed, ledger)) == [] : List<&2, String>}
          ih

# LAW: so the package's own files with nothing to say have no line
law clean_lines:
  for fs: List<&2, W.Source>
  for +rel: List<&2, String>
  for +dirs: List<&2, List<&2, String>>
  for +removed: List<&2, String>
  for +ledger: String
  for +ok: {Laws.clean(rel, dirs, removed, fs) == True{} : Bool}
  {Still.lines(Doc.own.files(rel, dirs, fs), removed, ledger) == [] : List<&2, String>}

def clean_lines(fs, rel, dirs, removed, ledger, ok):
  match fs:
    case []:
      {==}
    case W.Source{+at, +text} <> +tl:
      +here = Bool.or(Bool.not(Doc.own.at(rel, dirs, at)),
        List.is_empty(&2, String, Still.among(removed, DP.imports([W.Source{at, text}]))))
      clean_put(Doc.own.at(rel, dirs, at), W.Source{at, text}, Doc.own.files(rel, dirs, tl), removed, ledger,
        Eq.and.left(here, Laws.clean(rel, dirs, removed, tl), ok),
        clean_lines(tl, rel, dirs, removed, ledger,
          Eq.and.right(here, Laws.clean(rel, dirs, removed, tl), ok)))

def Laws.still_only_own(was, now, rel, fs, ok):
  clean_lines(fs, rel, Still.dirs(now), Still.gone(was, now, rel), J.ledger.at(rel), ok)

# ---------------------------------------------------------------------------
# the plan

# LAW: a plan with a file to report refuses and writes nothing
law unless_refuses:
  for still: List<&2, String>
  for +pl: P.Plan
  for s: {List.is_empty(&2, String, still) == False{} : Bool}
  {R.refuses(Rel.remove.unless(still, pl)) == True{} : Bool}

def unless_refuses(still, pl, s):
  match still:
    case []:
      Eq.bit.absurd2(&2, {R.refuses(Rel.remove.unless([], pl)) == True{} : Bool}, s)
    case _hd <> _tl:
      {==}

law unless_quiet:
  for still: List<&2, String>
  for +pl: P.Plan
  for s: {List.is_empty(&2, String, still) == False{} : Bool}
  {P.writes(Rel.remove.unless(still, pl)) == False{} : Bool}

def unless_quiet(still, pl, s):
  match still:
    case []:
      Eq.bit.absurd2(&2, {P.writes(Rel.remove.unless([], pl)) == False{} : Bool}, s)
    case _hd <> _tl:
      {==}

law unless_clean:
  for still: List<&2, String>
  for +pl: P.Plan
  for s: {List.is_empty(&2, String, still) == True{} : Bool}
  {Rel.remove.unless(still, pl) == pl : P.Plan}

def unless_clean(still, pl, s):
  match still:
    case []:
      {==}
    case hd <> tl:
      Eq.bit.absurd(&2, {Rel.remove.unless(hd <> tl, pl) == pl : P.Plan}, s)

def Laws.still_refuses(root, w, s):
  match w:
    case RR.World{+r, +here, +listing, +locks}:
      unless_refuses(Rel.remove.still(root, r), Rel.remove.joined(root, RR.World{r, here, listing, locks}), s)

def Laws.still_writes_nothing(root, w, s):
  match w:
    case RR.World{+r, +here, +listing, +locks}:
      unless_quiet(Rel.remove.still(root, r), Rel.remove.joined(root, RR.World{r, here, listing, locks}), s)

def Laws.still_clean(root, w, s):
  match w:
    case RR.World{+r, +here, +listing, +locks}:
      unless_clean(Rel.remove.still(root, r), Rel.remove.joined(root, RR.World{r, here, listing, locks}), s)

# LAW: a remove refused before the lock is planned at once
law refused_made:
  for edit: Bool
  for still: List<&2, String>
  for +root: Rel.Rooted
  for +w: RR.World
  for s: {List.is_empty(&2, String, still) == False{} : Bool}
  {Rel.remove.next.made(Bool.or(edit, Bool.not(List.is_empty(&2, String, still))), root, w)
    == RR.Planned{Rel.remove.plan(root, w)} : RR.Next}

def refused_made(edit, still, _root, _w, s):
  match edit:
    case True{}:
      {==}
    case False{}:
      match still:
        case []:
          Eq.bit.absurd2(&2, {Rel.remove.next.made(False{}, _root, _w) == RR.Planned{Rel.remove.plan(_root, _w)}
            : RR.Next}, s)
        case _hd <> _tl:
          {==}

def Laws.still_asks_nothing(root, w, s):
  match w:
    case RR.World{+r, +here, +listing, +locks}:
      refused_made(R.refuses(RP.plan(r)), Rel.remove.still(root, r), root, RR.World{r, here, listing, locks}, s)

# LAW: the rounds the interpreter runs end a remove that stops there
law stopped_round:
  for stops: Bool
  for +root: Rel.Rooted
  for +w: RR.World
  for r: {stops == True{} : Bool}
  {Rd.left.round(Rel.Inside{root}, Rd.left.at(stops, Rel.Inside{root}, w)) == RR.Planned{Rel.remove.plan(root, w)}
    : RR.Next}

def stopped_round(stops, root, w, r):
  match stops:
    case True{}:
      {==}
    case False{}:
      Eq.bit.absurd(&2, {Rd.left.round(Rel.Inside{root}, Rd.left.at(False{}, Rel.Inside{root}, w))
        == RR.Planned{Rel.remove.plan(root, w)} : RR.Next}, r)

# LAW: one with a file to report stops, whatever its own plan says
law or_stops:
  for edit: Bool
  for still: List<&2, String>
  for s: {List.is_empty(&2, String, still) == False{} : Bool}
  {Bool.or(edit, Bool.not(List.is_empty(&2, String, still))) == True{} : Bool}

def or_stops(edit, still, s):
  match edit:
    case True{}:
      {==}
    case False{}:
      match still:
        case []:
          Eq.bit.absurd2(&2, {Bool.or(False{}, Bool.not(List.is_empty(&2, String, []))) == True{} : Bool}, s)
        case _hd <> _tl:
          {==}

def Laws.still_round(root, w, s):
  match w:
    case RR.World{+r, +here, +listing, +locks}:
      stopped_round(Rel.remove.stops(Rel.Inside{root}, r), root, RR.World{r, here, listing, locks},
        or_stops(R.refuses(RP.plan(r)), Rel.remove.still(root, r), s))

# ---------------------------------------------------------------------------
# no new drift

# LAW: a list appended holds what either half does
law has_either:
  for a: List<&2, String>
  for +b: List<&2, String>
  for +x: String
  {DP.has(List.append(&2, String, a, b), x) == Bool.or(DP.has(a, x), DP.has(b, x)) : Bool}

# one step of it, with the head decided
law has_either.step:
  for bb: Bool
  for +l: Bool
  for +m: Bool
  for +n: Bool
  for ih: {l == Bool.or(m, n) : Bool}
  {DP.has.step(bb, _u => l) == Bool.or(DP.has.step(bb, _v => m), n) : Bool}

def has_either.step(bb, _l, _m, _n, ih):
  match bb:
    case True{}:
      {==}
    case False{}:
      ih

def has_either(a, b, x):
  match a:
    case []:
      {==}
    case +h <> +t:
      has_either.step(String.eq(h, x), DP.has(List.append(&2, String, t, b), x), DP.has(t, x), DP.has(b, x),
        has_either(t, b, x))

# LAW: a head kept or dropped by `missing` that is not the one asked about
# changes nothing
law missing_other:
  for c: Bool
  for +h: String
  for +rest: List<&2, String>
  for +x: String
  for +e: {String.eq(h, x) == False{} : Bool}
  {DP.has(DP.missing.put(c, h, rest), x) == DP.has(rest, x) : Bool}

def missing_other(c, h, rest, x, e):
  match c:
    case True{}:
      {==}
    case False{}:
      %Equal.sym(Bool, String.eq(h, x), False{}, e)
        : {DP.has.step(_, _u => DP.has(rest, x)) == DP.has(rest, x) : Bool}
      {==}

# LAW: a name `known` does not hold
law and_not:
  for held: Bool
  {False{} == Bool.and(held, False{}) : Bool}

def and_not(held):
  match held:
    case True{}:
      {==}
    case False{}:
      {==}

# LAW: what `missing` keeps is what is held and not known, with whether the
# head is the one asked about given as `b`, and whether it is known as `c`
law missing_step:
  for b: Bool
  for c: Bool
  for +h: String
  for +t: List<&2, String>
  for +known: List<&2, String>
  for +x: String
  for +eb: {String.eq(h, x) == b : Bool}
  for +ec: {DP.has(known, h) == c : Bool}
  for ih: {DP.has(DP.missing(t, known), x) == Bool.and(DP.has(t, x), Bool.not(DP.has(known, x))) : Bool}
  {DP.has(DP.missing.put(c, h, DP.missing(t, known)), x)
    == Bool.and(DP.has.step(b, _u => DP.has(t, x)), Bool.not(DP.has(known, x))) : Bool}

def missing_step(b, c, h, t, known, x, eb, ec, ih):
  match b:
    case False{}:
      Equal.trans(Bool, DP.has(DP.missing.put(c, h, DP.missing(t, known)), x), DP.has(DP.missing(t, known), x),
        Bool.and(DP.has(t, x), Bool.not(DP.has(known, x))), missing_other(c, h, DP.missing(t, known), x, eb), ih)
    case True{}:
      match c:
        case True{}:
          +same = Str.string_eq_true(h, x, eb)
          +held : {DP.has(known, x) == True{} : Bool} =
            (%same : {DP.has(known, _) == True{} : Bool}
            ec)
          %Equal.sym(Bool, DP.has(known, x), True{}, held)
            : {DP.has(DP.missing(t, known), x) == Bool.and(True{}, Bool.not(_)) : Bool}
          Equal.trans(Bool, DP.has(DP.missing(t, known), x), Bool.and(DP.has(t, x), Bool.not(DP.has(known, x))),
            False{}, ih,
            (%Equal.sym(Bool, DP.has(known, x), True{}, held)
              : {Bool.and(DP.has(t, x), Bool.not(_)) == False{} : Bool}
            Equal.sym(Bool, False{}, Bool.and(DP.has(t, x), False{}), and_not(DP.has(t, x)))))
        case False{}:
          +same = Str.string_eq_true(h, x, eb)
          +free : {DP.has(known, x) == False{} : Bool} =
            (%same : {DP.has(known, _) == False{} : Bool}
            ec)
          %Equal.sym(Bool, DP.has(known, x), False{}, free)
            : {DP.has.step(String.eq(h, x), _u => DP.has(DP.missing(t, known), x))
              == Bool.and(True{}, Bool.not(_)) : Bool}
          %Equal.sym(Bool, String.eq(h, x), True{}, eb)
            : {DP.has.step(_, _u => DP.has(DP.missing(t, known), x)) == True{} : Bool}
          {==}

# LAW: so `missing` holds a name exactly when the list does and `known` does
# not
law has_missing:
  for xs: List<&2, String>
  for +known: List<&2, String>
  for +x: String
  {DP.has(DP.missing(xs, known), x) == Bool.and(DP.has(xs, x), Bool.not(DP.has(known, x))) : Bool}

def has_missing(xs, known, x):
  match xs:
    case []:
      {==}
    case +h <> +t:
      missing_step(String.eq(h, x), DP.has(known, h), h, t, known, x, {==}, {==}, has_missing(t, known, x))

# LAW: a name the first file does not import, among all of theirs, is among
# the rest's
law rest_holds:
  for r1: Bool
  for n1: Bool
  for +rt: Bool
  for +nt: Bool
  for quiet: {Bool.or(Bool.or(r1, False{}), Bool.or(n1, False{})) == False{} : Bool}
  for held: {Bool.or(Bool.or(r1, rt), Bool.or(n1, nt)) == True{} : Bool}
  {Bool.or(rt, nt) == True{} : Bool}

def rest_holds(r1, n1, rt, nt, quiet, held):
  match r1 n1:
    case False{} False{}:
      held
    case True{} _:
      Eq.bit.absurd2(&2, {Bool.or(rt, nt) == True{} : Bool}, quiet)
    case False{} True{}:
      Eq.bit.absurd2(&2, {Bool.or(rt, nt) == True{} : Bool}, quiet)

# the names files import by hash and by name, each as often as they do
def spelled(+fs: List<&2, W.Source>) -> List<&2, String>:
  List.append(&2, String, P.roots(fs), P.roots.named(fs))

# LAW: what a list of files import is what the first does and what the rest do
law spelled_parts:
  for +src: W.Source
  for +tl: List<&2, W.Source>
  for +x: String
  {DP.has(spelled(src <> tl), x)
    == Bool.or(Bool.or(DP.has(P.roots.one(src), x), DP.has(P.roots(tl), x)),
      Bool.or(DP.has(P.roots.named.one(src), x), DP.has(P.roots.named(tl), x))) : Bool}

def spelled_parts(src, tl, x):
  Equal.trans(Bool, DP.has(spelled(src <> tl), x),
    Bool.or(DP.has(List.append(&2, String, P.roots.one(src), P.roots(tl)), x),
      DP.has(List.append(&2, String, P.roots.named.one(src), P.roots.named(tl)), x)),
    Bool.or(Bool.or(DP.has(P.roots.one(src), x), DP.has(P.roots(tl), x)),
      Bool.or(DP.has(P.roots.named.one(src), x), DP.has(P.roots.named(tl), x))),
    has_either(List.append(&2, String, P.roots.one(src), P.roots(tl)),
      List.append(&2, String, P.roots.named.one(src), P.roots.named(tl)), x),
    (%Equal.sym(Bool, DP.has(List.append(&2, String, P.roots.one(src), P.roots(tl)), x),
        Bool.or(DP.has(P.roots.one(src), x), DP.has(P.roots(tl), x)), has_either(P.roots.one(src), P.roots(tl), x))
      : {Bool.or(_, DP.has(List.append(&2, String, P.roots.named.one(src), P.roots.named(tl)), x))
        == Bool.or(Bool.or(DP.has(P.roots.one(src), x), DP.has(P.roots(tl), x)),
          Bool.or(DP.has(P.roots.named.one(src), x), DP.has(P.roots.named(tl), x))) : Bool}
    %Equal.sym(Bool, DP.has(List.append(&2, String, P.roots.named.one(src), P.roots.named(tl)), x),
        Bool.or(DP.has(P.roots.named.one(src), x), DP.has(P.roots.named(tl), x)),
        has_either(P.roots.named.one(src), P.roots.named(tl), x))
      : {Bool.or(Bool.or(DP.has(P.roots.one(src), x), DP.has(P.roots(tl), x)), _)
        == Bool.or(Bool.or(DP.has(P.roots.one(src), x), DP.has(P.roots(tl), x)),
          Bool.or(DP.has(P.roots.named.one(src), x), DP.has(P.roots.named(tl), x))) : Bool}
    {==}))

# LAW: and one file's imports are its own two lists
law imports_one:
  for +src: W.Source
  for +x: String
  {DP.has(DP.imports([src]), x)
    == Bool.or(Bool.or(DP.has(P.roots.one(src), x), False{}),
      Bool.or(DP.has(P.roots.named.one(src), x), False{})) : Bool}

def imports_one(src, x):
  Equal.trans(Bool, DP.has(DP.imports([src]), x), DP.has(spelled([src]), x),
    Bool.or(Bool.or(DP.has(P.roots.one(src), x), False{}), Bool.or(DP.has(P.roots.named.one(src), x), False{})),
    D.once_has(spelled([src]), x), spelled_parts(src, [], x))

# LAW: a name removed that some file of a list imports gives the list a line,
# with whether the first one imports it given as `b`
law some_line.step:
  for b: Bool
  for +src: W.Source
  for +tl: List<&2, W.Source>
  for +removed: List<&2, String>
  for +ledger: String
  for +item: String
  for +e: {DP.has(DP.imports([src]), item) == b : Bool}
  for +out: {DP.has(removed, item) == True{} : Bool}
  for held: {DP.has(spelled(src <> tl), item) == True{} : Bool}
  for ih: {DP.has(spelled(tl), item) == True{} : Bool}
    -> {List.is_empty(&2, String, Still.lines(tl, removed, ledger)) == False{} : Bool}
  {List.is_empty(&2, String, Still.lines(src <> tl, removed, ledger)) == False{} : Bool}

def some_line.step(b, src, tl, removed, ledger, item, e, out, held, ih):
  match b:
    case True{}:
      match src:
        case W.Source{+at, +text}:
          +mine = DP.imports([W.Source{at, text}])
          append_left(Still.one(W.Source{at, text}, removed, ledger), Still.lines(tl, removed, ledger),
            said_line(Still.among(removed, mine), at, ledger,
              held_some(Still.among(removed, mine), item,
                Equal.trans(Bool, DP.has(Still.among(removed, mine), item), DP.has(removed, item), True{},
                  among_has(removed, mine, item, e), out))))
    case False{}:
      append_right(Still.one(src, removed, ledger), Still.lines(tl, removed, ledger),
        ih(Equal.trans(Bool, DP.has(spelled(tl), item),
          Bool.or(DP.has(P.roots(tl), item), DP.has(P.roots.named(tl), item)), True{},
          has_either(P.roots(tl), P.roots.named(tl), item),
          rest_holds(DP.has(P.roots.one(src), item), DP.has(P.roots.named.one(src), item),
            DP.has(P.roots(tl), item), DP.has(P.roots.named(tl), item),
            Equal.trans(Bool, Bool.or(Bool.or(DP.has(P.roots.one(src), item), False{}),
                Bool.or(DP.has(P.roots.named.one(src), item), False{})), DP.has(DP.imports([src]), item), False{},
              Equal.sym(Bool, DP.has(DP.imports([src]), item),
                Bool.or(Bool.or(DP.has(P.roots.one(src), item), False{}),
                  Bool.or(DP.has(P.roots.named.one(src), item), False{})), imports_one(src, item)), e),
            Equal.trans(Bool, Bool.or(Bool.or(DP.has(P.roots.one(src), item), DP.has(P.roots(tl), item)),
                Bool.or(DP.has(P.roots.named.one(src), item), DP.has(P.roots.named(tl), item))),
              DP.has(spelled(src <> tl), item), True{},
              Equal.sym(Bool, DP.has(spelled(src <> tl), item),
                Bool.or(Bool.or(DP.has(P.roots.one(src), item), DP.has(P.roots(tl), item)),
                  Bool.or(DP.has(P.roots.named.one(src), item), DP.has(P.roots.named(tl), item))),
                spelled_parts(src, tl, item)), held)))))

# LAW: so it does, wherever the file is
law some_line:
  for fs: List<&2, W.Source>
  for +removed: List<&2, String>
  for +ledger: String
  for +item: String
  for +out: {DP.has(removed, item) == True{} : Bool}
  for held: {DP.has(spelled(fs), item) == True{} : Bool}
  {List.is_empty(&2, String, Still.lines(fs, removed, ledger)) == False{} : Bool}

def some_line(fs, removed, ledger, item, out, held):
  match fs:
    case []:
      Eq.bit.absurd(&2, {List.is_empty(&2, String, Still.lines([], removed, ledger)) == False{} : Bool}, held)
    case +h <> +t:
      some_line.step(DP.has(DP.imports([h]), item), h, t, removed, ledger, item, {==}, out, held,
        z => some_line(t, removed, ledger, item, out, z))

# LAW: with no line, no name removed is among the files' imports, with whether
# it is removed given as `b`
law none_removed:
  for b: Bool
  for +fs: List<&2, W.Source>
  for +removed: List<&2, String>
  for +ledger: String
  for +item: String
  for +e: {DP.has(removed, item) == b : Bool}
  for quiet: {List.is_empty(&2, String, Still.lines(fs, removed, ledger)) == True{} : Bool}
  for +imp: {DP.has(DP.imports(fs), item) == True{} : Bool}
  {b == False{} : Bool}

def none_removed(b, fs, removed, ledger, item, e, quiet, imp):
  match b:
    case False{}:
      {==}
    case True{}:
      +held : {DP.has(spelled(fs), item) == True{} : Bool} =
        Equal.trans(Bool, DP.has(spelled(fs), item), DP.has(DP.imports(fs), item), True{},
          Equal.sym(Bool, DP.has(DP.imports(fs), item), DP.has(spelled(fs), item), D.once_has(spelled(fs), item)), imp)
      Eq.bit.absurd2(&2, {True{} == False{} : Bool},
        Equal.trans(Bool, True{}, List.is_empty(&2, String, Still.lines(fs, removed, ledger)), False{},
          Equal.sym(Bool, List.is_empty(&2, String, Still.lines(fs, removed, ledger)), True{}, quiet),
          some_line(fs, removed, ledger, item, e, held)))

# LAW: an import unnamed after, of a name not removed, was unnamed before:
# `h` whether it is imported, `a` and `n` whether it was named and is
law unnamed_before:
  for h: Bool
  for a: Bool
  for n: Bool
  for after: {Bool.and(h, Bool.not(n)) == True{} : Bool}
  for kept: {Bool.and(a, Bool.not(n)) == False{} : Bool}
  {Bool.and(h, Bool.not(a)) == True{} : Bool}

def unnamed_before(h, a, n, after, kept):
  match h a n:
    case True{} False{} False{}:
      {==}
    case True{} True{} False{}:
      Eq.bit.absurd2(&2, {Bool.and(True{}, Bool.not(True{})) == True{} : Bool}, kept)
    case True{} _ True{}:
      Eq.bit.absurd(&2, {Bool.and(True{}, Bool.not(a)) == True{} : Bool}, after)
    case False{} _ _:
      Eq.bit.absurd(&2, {Bool.and(False{}, Bool.not(a)) == True{} : Bool}, after)

# LAW: the half of an import unnamed that says it is imported
law imported:
  for h: Bool
  for n: Bool
  for e: {Bool.and(h, Bool.not(n)) == True{} : Bool}
  {h == True{} : Bool}

def imported(h, n, e):
  match h:
    case True{}:
      {==}
    case False{}:
      Eq.bit.absurd(&2, {False{} == True{} : Bool}, e)

def Laws.still_no_new_drift(was, now, rel, fs, item, quiet, after):
  +own = Doc.own.files(rel, Still.dirs(J.Read{now}), fs)
  +hs = DP.imports(own)
  +a = Still.named(was, rel)
  +n = Still.named(now, rel)
  +removed = DP.missing(a, n)
  +unnamed : {Bool.and(DP.has(hs, item), Bool.not(DP.has(n, item))) == True{} : Bool} =
    Equal.trans(Bool, Bool.and(DP.has(hs, item), Bool.not(DP.has(n, item))), DP.has(DP.missing(hs, n), item), True{},
      Equal.sym(Bool, DP.has(DP.missing(hs, n), item), Bool.and(DP.has(hs, item), Bool.not(DP.has(n, item))),
        has_missing(hs, n, item)), after)
  +kept : {Bool.and(DP.has(a, item), Bool.not(DP.has(n, item))) == False{} : Bool} =
    Equal.trans(Bool, Bool.and(DP.has(a, item), Bool.not(DP.has(n, item))), DP.has(removed, item), False{},
      Equal.sym(Bool, DP.has(removed, item), Bool.and(DP.has(a, item), Bool.not(DP.has(n, item))),
        has_missing(a, n, item)),
      none_removed(DP.has(removed, item), own, removed, J.ledger.at(rel), item, {==}, quiet,
        imported(DP.has(hs, item), DP.has(n, item), unnamed)))
  Equal.trans(Bool, DP.has(DP.missing(hs, a), item), Bool.and(DP.has(hs, item), Bool.not(DP.has(a, item))), True{},
    has_missing(hs, a, item),
    unnamed_before(DP.has(hs, item), DP.has(a, item), DP.has(n, item), unnamed, kept))

# LAW: a remove that succeeds reports no file, with whether it does given as
# `b`
law quiet_when_ok:
  for b: Bool
  for +root: Rel.Rooted
  for +rw: RP.World
  for +here: String
  for +listing: W.Listing
  for +locks: List<&2, W.Reply>
  for +e: {List.is_empty(&2, String, Rel.remove.still(root, rw)) == b : Bool}
  for ok: {R.refuses(Rel.remove.plan(root, RR.World{rw, here, listing, locks})) == False{} : Bool}
  {b == True{} : Bool}

def quiet_when_ok(b, root, rw, here, listing, locks, e, ok):
  match b:
    case True{}:
      {==}
    case False{}:
      +pl = Rel.remove.plan(root, RR.World{rw, here, listing, locks})
      Eq.bit.absurd2(&2, {False{} == True{} : Bool},
        Equal.trans(Bool, True{}, R.refuses(pl), False{},
          Equal.sym(Bool, R.refuses(pl), True{}, Laws.still_refuses(root, RR.World{rw, here, listing, locks}, e)), ok))

def Laws.remove_adds_no_drift(
  at0,
  rel,
  book,
  found,
  fs,
  lock,
  rw,
  here,
  listing,
  locks,
  was,
  now,
  item,
  e1,
  e2,
  ok,
  after
):
  +root : Rel.Rooted = Rel.Rooted{at0, rel, book, found, W.Listed{fs}, lock}
  +quiet : {List.is_empty(&2, String, Rel.remove.still(root, rw)) == True{} : Bool} =
    quiet_when_ok(List.is_empty(&2, String, Rel.remove.still(root, rw)), root, rw, here, listing, locks, {==}, ok)
  +over : {List.is_empty(&2, String, Still.of.listed(W.Listed{fs}, J.Read{was}, J.Read{now}, rel)) == True{} : Bool} =
    (%e1 : {List.is_empty(&2, String, Still.of.listed(W.Listed{fs}, _, J.Read{now}, rel)) == True{} : Bool}
    %e2 : {List.is_empty(&2, String, Still.of.listed(W.Listed{fs}, J.resolved(book, found, J.files(W.Listed{fs})), _,
      rel)) == True{} : Bool}
    quiet)
  Laws.still_no_new_drift(was, now, rel, fs, item, over, after)
