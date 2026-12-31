# proofs of laws/MemberWalkedAsAdded.bend
import Base
import ../src/check/eq.bend as Eq
import ../src/check/str.bend as Str
import ../src/pkg/pkg.bend as K
import ../src/pkg/path.bend as P
import ../src/lock/lock.bend as L
import ../src/lock/book.bend as Book
import ../src/ws/workspace.bend as WWorkspace
import ../src/ws/joint.bend as J
import ../laws/MemberWalkedAsAdded.bend as Laws

# what ez lists of a checkout, as the tree a member is walked over
def cut(+cs: List<&2, K.Source>, +pn: L.Pins) -> K.Tree:
  K.Tree{True{}, J.tree(Laws.others(cs, pn), Laws.bends(cs)), []}

# the whole checkout, as the tree `ez add` walks
def full(+cs: List<&2, K.Source>) -> K.Tree:
  K.Tree{True{}, cs, []}

# ---------------------------------------------------------------------------
# a path has one text

# LAW: a path that is no `.bend` file is not one of the `.bend` files
law bend_missed:
  for hit: Bool
  for bend: Bool
  for +h: String
  for +text: String
  for +at: String
  for +none: {String.ends_with(at, ".bend") == False{} : Bool}
  for +eh: {String.eq(h, at) == hit : Bool}
  for eb: {String.ends_with(h, ".bend") == bend : Bool}
  for +rest: List<&2, K.Source>
  for +more: List<&2, K.Source>
  for ih: {K.look(List.append(&2, K.Source, rest, more), at) == K.look(more, at) : Maybe<&2, String>}
  {K.look(List.append(&2, K.Source, Laws.bends.put(bend, K.Source{h, text}, rest), more), at)
    == K.look(more, at) : Maybe<&2, String>}

def bend_missed(hit, bend, h, text, at, none, eh, eb, rest, more, ih):
  match hit bend:
    case True{} False{}:
      ih
    case False{} False{}:
      ih
    case False{} True{}:
      %Equal.sym(Bool, String.eq(h, at), False{}, eh)
        : {K.look.step(_, text, _u => K.look(List.append(&2, K.Source, rest, more), at)) == K.look(more, at)
          : Maybe<&2, String>}
      ih
    case True{} True{}:
      Eq.bit.absurd(&2, {K.look(List.append(&2, K.Source, K.Source{h, text} <> rest, more), at)
        == K.look(more, at) : Maybe<&2, String>},
        %none : {_ == True{} : Bool}
        %Str.string_eq_true(h, at, eh) : {String.ends_with(_, ".bend") == True{} : Bool}
        eb)

# LAW: so the `.bend` files in front of a list change nothing for it
law bends_missed:
  for cs: List<&2, K.Source>
  for +at: String
  for +none: {String.ends_with(at, ".bend") == False{} : Bool}
  for +more: List<&2, K.Source>
  {K.look(List.append(&2, K.Source, Laws.bends(cs), more), at) == K.look(more, at) : Maybe<&2, String>}

def bends_missed(cs, at, none, more):
  match cs:
    case []:
      {==}
    case K.Source{+h, +text} <> +tl:
      bend_missed(String.eq(h, at), String.ends_with(h, ".bend"), h, text, at, none, {==}, {==},
        Laws.bends(tl), more, bends_missed(tl, at, none, more))

# LAW: a file at another path changes nothing for a path, wherever it stands
law other_missed:
  for xs: List<&2, K.Source>
  for +h: String
  for +text: String
  for +at: String
  for +no: {String.eq(h, at) == False{} : Bool}
  for +more: List<&2, K.Source>
  {K.look(List.append(&2, K.Source, xs, K.Source{h, text} <> more), at)
    == K.look(List.append(&2, K.Source, xs, more), at) : Maybe<&2, String>}

# LAW: with the first file of the list in hand
law other_step:
  for hit: Bool
  for +text: String
  for +aa: Maybe<&2, String>
  for +bb: Maybe<&2, String>
  for same: {aa == bb : Maybe<&2, String>}
  {K.look.step(hit, text, _u => aa) == K.look.step(hit, text, _u => bb) : Maybe<&2, String>}

def other_step(hit, _text, _aa, _bb, same):
  match hit:
    case True{}:
      {==}
    case False{}:
      same

def other_missed(xs, h, text, at, no, more):
  match xs:
    case []:
      %Equal.sym(Bool, String.eq(h, at), False{}, no)
        : {K.look.step(_, text, _u => K.look(more, at)) == K.look(more, at) : Maybe<&2, String>}
      {==}
    case K.Source{+hx, +tx} <> +tl:
      other_step(String.eq(hx, at), tx,
        K.look(List.append(&2, K.Source, tl, K.Source{h, text} <> more), at),
        K.look(List.append(&2, K.Source, tl, more), at), other_missed(tl, h, text, at, no, more))

# LAW: a file that is no `.bend` file is found where the whole checkout has it
law other_found:
  for hit: Bool
  for +h: String
  for +text: String
  for +tl: List<&2, K.Source>
  for +at: String
  for +more: List<&2, K.Source>
  for +eh: {String.eq(h, at) == hit : Bool}
  for +none: {String.ends_with(h, ".bend") == False{} : Bool}
  for ih: {K.look(List.append(&2, K.Source, Laws.bends(tl), more), at) == K.look(tl, at) : Maybe<&2, String>}
  {K.look(List.append(&2, K.Source, Laws.bends(tl), K.Source{h, text} <> more), at)
    == K.look.step(hit, text, _u => K.look(tl, at)) : Maybe<&2, String>}

def other_found(hit, h, text, tl, at, more, eh, none, ih):
  match hit:
    case False{}:
      %Equal.sym(Maybe<&2, String>,
        K.look(List.append(&2, K.Source, Laws.bends(tl), K.Source{h, text} <> more), at),
        K.look(List.append(&2, K.Source, Laws.bends(tl), more), at),
        other_missed(Laws.bends(tl), h, text, at, eh, more)) : {_ == K.look(tl, at) : Maybe<&2, String>}
      ih
    case True{}:
      %Equal.sym(Maybe<&2, String>,
        K.look(List.append(&2, K.Source, Laws.bends(tl), K.Source{h, text} <> more), at),
        K.look(K.Source{h, text} <> more, at),
        bends_missed(tl, at, %Str.string_eq_true(h, at, eh) : {String.ends_with(_, ".bend") == False{} : Bool}
          none, K.Source{h, text} <> more)) : {_ == Some{text} : Maybe<&2, String>}
      %Equal.sym(Bool, String.eq(h, at), True{}, eh)
        : {K.look.step(_, text, _u => K.look(more, at)) == Some{text} : Maybe<&2, String>}
      {==}

# LAW: a file of a checkout, `.bend` or not, is found as the checkout has it
law file_found:
  for bend: Bool
  for +h: String
  for +text: String
  for +tl: List<&2, K.Source>
  for +pn: L.Pins
  for +at: String
  for +eb: {String.ends_with(h, ".bend") == bend : Bool}
  for +ih: {K.look(J.tree(Laws.others(tl, pn), Laws.bends(tl)), at) == K.look(tl, at) : Maybe<&2, String>}
  {K.look(J.tree(Laws.others.put(bend, J.found(h, text, pn), Laws.others(tl, pn)),
    Laws.bends.put(bend, K.Source{h, text}, Laws.bends(tl))), at)
    == K.look(K.Source{h, text} <> tl, at) : Maybe<&2, String>}

def file_found(bend, h, text, tl, pn, at, eb, ih):
  match bend:
    case True{}:
      other_step(String.eq(h, at), text, K.look(J.tree(Laws.others(tl, pn), Laws.bends(tl)), at),
        K.look(tl, at), ih)
    case False{}:
      other_found(String.eq(h, at), h, text, tl, at, J.along(Laws.others(tl, pn)), {==}, eb, ih)

# LAW: what ez lists of a checkout holds at each path what the checkout holds
law listed_looks:
  for cs: List<&2, K.Source>
  for +pn: L.Pins
  for +at: String
  {K.look(J.tree(Laws.others(cs, pn), Laws.bends(cs)), at) == K.look(cs, at) : Maybe<&2, String>}

def listed_looks(cs, pn, at):
  match cs:
    case []:
      {==}
    case K.Source{+h, +text} <> +tl:
      file_found(String.ends_with(h, ".bend"), h, text, tl, pn, at, {==}, listed_looks(tl, pn, at))

# LAW: so the two trees say the same of a path
law finds_same:
  for +cs: List<&2, K.Source>
  for +pn: L.Pins
  for +at: String
  {K.find(cut(cs, pn), at) == K.find(full(cs), at) : K.Look}

def finds_same(cs, pn, at):
  %listed_looks(cs, pn, at)
    : {K.find(cut(cs, pn), at) == K.find.got(_, True{}, [], at) : K.Look}
  {==}

# ---------------------------------------------------------------------------
# the walk asks a tree nothing else

# LAW: a foreign body is taken from the two alike
law body_same:
  for got: K.Look
  for +cs: List<&2, K.Source>
  for +pn: L.Pins
  for +at: String
  for +raw: String
  {K.foreign.put(got, cut(cs, pn), at, raw) == K.foreign.put(got, full(cs), at, raw) : List<&2, K.Hit>}

def body_same(got, cs, pn, at, raw):
  match got:
    case K.Here{+text}:
      %finds_same(cs, pn, K.beside(at))
        : {K.foreign.put(K.Here{text}, cut(cs, pn), at, raw)
          == K.Hit{raw, text} <> K.license.put(_, K.beside(raw)) : List<&2, K.Hit>}
      {==}
    case K.Absent{}:
      {==}
    case K.Unasked{}:
      {==}

# LAW: and every foreign body of a file
law bodies_same:
  for ats: List<&2, String>
  for +cs: List<&2, K.Source>
  for +pn: L.Pins
  for +dir: String
  for +nd: String
  {K.foreigns(cut(cs, pn), dir, nd, ats) == K.foreigns(full(cs), dir, nd, ats) : List<&2, K.Hit>}

def bodies_same(ats, cs, pn, dir, nd):
  match ats:
    case []:
      {==}
    case +h <> +t:
      +at = P.join(dir, h)
      +raw = P.join(nd, h)
      %bodies_same(t, cs, pn, dir, nd)
        : {K.foreigns(cut(cs, pn), dir, nd, h <> t)
          == List.append(&2, K.Hit, K.foreign.put(K.find(full(cs), at), full(cs), at, raw), _) : List<&2, K.Hit>}
      %body_same(K.find(full(cs), at), cs, pn, at, raw)
        : {K.foreigns(cut(cs, pn), dir, nd, h <> t)
          == List.append(&2, K.Hit, _, K.foreigns(cut(cs, pn), dir, nd, t)) : List<&2, K.Hit>}
      %finds_same(cs, pn, at)
        : {K.foreigns(cut(cs, pn), dir, nd, h <> t) == List.append(&2, K.Hit,
          K.foreign.put(_, cut(cs, pn), at, raw), K.foreigns(cut(cs, pn), dir, nd, t)) : List<&2, K.Hit>}
      {==}

# LAW: a file that may stop the walk stops it alike, when what follows does
law asked_same:
  for got: K.Look
  for +at: String
  for +aa: K.Stop
  for +bb: K.Stop
  for same: {aa == bb : K.Stop}
  {K.asked(got, at, _u => aa) == K.asked(got, at, _u => bb) : K.Stop}

def asked_same(got, _at, _aa, _bb, same):
  match got:
    case K.Here{_text}:
      same
    case K.Absent{}:
      same
    case K.Unasked{}:
      {==}

# LAW: a foreign body inside the checkout does
law body_asked_same:
  for got: K.Look
  for +cs: List<&2, K.Source>
  for +pn: L.Pins
  for +at: String
  for +aa: K.Stop
  for +bb: K.Stop
  for same: {aa == bb : K.Stop}
  {K.foreign.asked(got, cut(cs, pn), at, _u => aa) == K.foreign.asked(got, full(cs), at, _u => bb) : K.Stop}

def body_asked_same(got, cs, pn, at, aa, bb, same):
  match got:
    case K.Here{_text}:
      %finds_same(cs, pn, K.beside(at))
        : {K.asked(K.find(cut(cs, pn), K.beside(at)), K.beside(at), _u => aa)
          == K.asked(_, K.beside(at), _u => bb) : K.Stop}
      asked_same(K.find(cut(cs, pn), K.beside(at)), K.beside(at), aa, bb, same)
    case K.Absent{}:
      same
    case K.Unasked{}:
      {==}

# LAW: and one that climbs out of it
law judge_same:
  for out: Bool
  for +cs: List<&2, K.Source>
  for +pn: L.Pins
  for +at: String
  for +raw: String
  for +aa: K.Stop
  for +bb: K.Stop
  for same: {aa == bb : K.Stop}
  {K.foreign.judge(out, cut(cs, pn), at, raw, _u => aa) == K.foreign.judge(out, full(cs), at, raw, _u => bb)
    : K.Stop}

def judge_same(out, cs, pn, at, raw, aa, bb, same):
  match out:
    case True{}:
      {==}
    case False{}:
      %finds_same(cs, pn, at)
        : {K.foreign.asked(K.find(cut(cs, pn), at), cut(cs, pn), at, _u => aa)
          == K.foreign.asked(_, full(cs), at, _u => bb) : K.Stop}
      body_asked_same(K.find(cut(cs, pn), at), cs, pn, at, aa, bb, same)

# LAW: so the first foreign body that stops the walk is the same one
law check_same:
  for ats: List<&2, String>
  for +cs: List<&2, K.Source>
  for +pn: L.Pins
  for +dir: String
  for +nd: String
  {K.foreign.check(cut(cs, pn), dir, nd, ats) == K.foreign.check(full(cs), dir, nd, ats) : K.Stop}

def check_same(ats, cs, pn, dir, nd):
  match ats:
    case []:
      {==}
    case +h <> +t:
      judge_same(K.outside(P.join(dir, h)), cs, pn, P.join(dir, h), P.join(nd, h),
        K.foreign.check(cut(cs, pn), dir, nd, t), K.foreign.check(full(cs), dir, nd, t),
        check_same(t, cs, pn, dir, nd))

# LAW: a name the hub rules out stops the walk before them
law named_same:
  for none: Bool
  for +nv: String
  for +aa: K.Stop
  for +bb: K.Stop
  for same: {aa == bb : K.Stop}
  {K.named.check.at(none, nv, _u => aa) == K.named.check.at(none, nv, _u => bb) : K.Stop}

def named_same(none, _nv, _aa, _bb, same):
  match none:
    case True{}:
      same
    case False{}:
      {==}

# LAW: a file whose stops are settled is kept alike
law kept_same:
  for stop: K.Stop
  for +cs: List<&2, K.Source>
  for +pn: L.Pins
  for +opened: K.Opened
  for +eb: String
  for +seen: List<&2, String>
  for +out: List<&2, K.Hit>
  for +rest: List<&2, K.Task>
  {K.visit.put(stop, cut(cs, pn), opened, eb, seen, out, rest)
    == K.visit.put(stop, full(cs), opened, eb, seen, out, rest) : K.State}

def kept_same(stop, cs, pn, opened, eb, seen, out, rest):
  match stop:
    case K.Going{}:
      match opened:
        case K.Opened{+file, +ns, +text, +sc}:
          +dd = P.dir(file)
          +nd = K.nsdir(ns)
          +raw = K.raw_of(ns, eb)
          +queue = List.append(&2, K.Task, K.tasks(dd, nd, K.scan.mods(sc)), rest)
          %bodies_same(K.scan.foreign(sc), cs, pn, dd, nd)
            : {K.visit.keep(cut(cs, pn), K.Opened{file, ns, text, sc}, eb, seen, out, rest)
              == K.State{file <> seen, K.Hit{raw, text} <> List.append(&2, K.Hit,
                K.license.put(K.find(full(cs), K.beside(file)), K.beside(raw)),
                List.append(&2, K.Hit, _, out)), K.Going{}, queue} : K.State}
          %finds_same(cs, pn, K.beside(file))
            : {K.visit.keep(cut(cs, pn), K.Opened{file, ns, text, sc}, eb, seen, out, rest)
              == K.State{file <> seen, K.Hit{raw, text} <> List.append(&2, K.Hit,
                K.license.put(_, K.beside(raw)),
                List.append(&2, K.Hit, K.foreigns(cut(cs, pn), dd, nd, K.scan.foreign(sc)), out)),
                K.Going{}, queue} : K.State}
          {==}
    case K.Missing{_at}:
      {==}
    case K.Climbs{_at}:
      {==}
    case K.Asking{_at}:
      {==}
    case K.Spent{}:
      {==}
    case K.Unnamed{_nv}:
      {==}

# what may stop the walk at a file: the LICENSE beside it, a name it imports,
# and its foreign bodies
def stops(+tree: K.Tree, +text: String, +file: String, +ns: String) -> K.Stop:
  K.asked(K.find(tree, K.beside(file)), K.beside(file),
    _u => K.named.check(K.unnamed(K.scan.mods(K.scan(text))),
      _v => K.foreign.check(tree, P.dir(file), K.nsdir(ns), K.scan.foreign(K.scan(text)))))

# LAW: a file is stopped alike
law stops_same:
  for +cs: List<&2, K.Source>
  for +pn: L.Pins
  for +text: String
  for +file: String
  for +ns: String
  {stops(cut(cs, pn), text, file, ns) == stops(full(cs), text, file, ns) : K.Stop}

def stops_same(cs, pn, text, file, ns):
  +nv = K.unnamed(K.scan.mods(K.scan(text)))
  +ats = K.scan.foreign(K.scan(text))
  +aa = K.foreign.check(cut(cs, pn), P.dir(file), K.nsdir(ns), ats)
  +bb = K.foreign.check(full(cs), P.dir(file), K.nsdir(ns), ats)
  %finds_same(cs, pn, K.beside(file))
    : {stops(cut(cs, pn), text, file, ns)
      == K.asked(_, K.beside(file), _u => K.named.check(nv, _v => bb)) : K.Stop}
  asked_same(K.find(cut(cs, pn), K.beside(file)), K.beside(file), K.named.check(nv, _v => aa),
    K.named.check(nv, _v => bb), named_same(String.is_empty(nv), nv, aa, bb,
      check_same(ats, cs, pn, P.dir(file), K.nsdir(ns))))

# LAW: a file is visited alike, there or not
law have_same:
  for got: K.Look
  for +cs: List<&2, K.Source>
  for +pn: L.Pins
  for +file: String
  for +ns: String
  for +eb: String
  for +seen: List<&2, String>
  for +out: List<&2, K.Hit>
  for +rest: List<&2, K.Task>
  {K.visit.have(got, cut(cs, pn), file, ns, eb, seen, out, rest)
    == K.visit.have(got, full(cs), file, ns, eb, seen, out, rest) : K.State}

def have_same(got, cs, pn, file, ns, eb, seen, out, rest):
  match got:
    case K.Absent{}:
      {==}
    case K.Unasked{}:
      {==}
    case K.Here{+text}:
      +opened = {K.Opened{file, ns, text, K.scan(text)} : K.Opened}
      %stops_same(cs, pn, text, file, ns)
        : {K.visit.put(stops(cut(cs, pn), text, file, ns), cut(cs, pn), opened, eb, seen, out, rest)
          == K.visit.put(_, full(cs), opened, eb, seen, out, rest) : K.State}
      kept_same(stops(cut(cs, pn), text, file, ns), cs, pn, opened, eb, seen, out, rest)

# LAW: and one above the checkout's top
law in_same:
  for over: Bool
  for +cs: List<&2, K.Source>
  for +pn: L.Pins
  for +file: String
  for +ns: String
  for +eb: String
  for +seen: List<&2, String>
  for +out: List<&2, K.Hit>
  for +rest: List<&2, K.Task>
  {K.visit.in(over, cut(cs, pn), file, ns, eb, seen, out, rest)
    == K.visit.in(over, full(cs), file, ns, eb, seen, out, rest) : K.State}

def in_same(over, cs, pn, file, ns, eb, seen, out, rest):
  match over:
    case True{}:
      {==}
    case False{}:
      %finds_same(cs, pn, file)
        : {K.visit.have(K.find(cut(cs, pn), file), cut(cs, pn), file, ns, eb, seen, out, rest)
          == K.visit.have(_, full(cs), file, ns, eb, seen, out, rest) : K.State}
      have_same(K.find(cut(cs, pn), file), cs, pn, file, ns, eb, seen, out, rest)

# LAW: and one visited before
law go_same:
  for hit: Bool
  for +cs: List<&2, K.Source>
  for +pn: L.Pins
  for +file: String
  for +ns: String
  for +eb: String
  for +seen: List<&2, String>
  for +out: List<&2, K.Hit>
  for +rest: List<&2, K.Task>
  {K.visit.go(hit, cut(cs, pn), file, ns, eb, seen, out, rest)
    == K.visit.go(hit, full(cs), file, ns, eb, seen, out, rest) : K.State}

def go_same(hit, cs, pn, file, ns, eb, seen, out, rest):
  match hit:
    case True{}:
      {==}
    case False{}:
      in_same(K.outside(file), cs, pn, file, ns, eb, seen, out, rest)

# LAW: so each step is the same step
law step_same:
  for st: K.State
  for +cs: List<&2, K.Source>
  for +pn: L.Pins
  for +eb: String
  {K.step(cut(cs, pn), eb, st) == K.step(full(cs), eb, st) : K.State}

def step_same(st, cs, pn, eb):
  match st:
    case K.State{+seen, +out, +stop, queue}:
      match queue:
        case []:
          {==}
        case K.Task{+file, +ns} <> +t:
          go_same(K.seen.has(seen, file), cs, pn, file, ns, eb, seen, out, t)

# LAW: and the walk is the same walk
law walk_same:
  for fuel: Nat
  for +cs: List<&2, K.Source>
  for +pn: L.Pins
  for +eb: String
  for +st: K.State
  {K.walk(fuel, cut(cs, pn), eb, st) == K.walk(fuel, full(cs), eb, st) : K.State}

# LAW: with it known whether the walk is over
law more_same:
  for done: Bool
  for +fuel: Nat
  for +cs: List<&2, K.Source>
  for +pn: L.Pins
  for +eb: String
  for +st: K.State
  for ih: {K.walk(fuel, cut(cs, pn), eb, K.step(cut(cs, pn), eb, st))
    == K.walk(fuel, full(cs), eb, K.step(cut(cs, pn), eb, st)) : K.State}
  {K.walk.more(done, st, now => K.walk(fuel, cut(cs, pn), eb, K.step(cut(cs, pn), eb, now)))
    == K.walk.more(done, st, now => K.walk(fuel, full(cs), eb, K.step(full(cs), eb, now))) : K.State}

def more_same(done, fuel, cs, pn, eb, st, ih):
  match done:
    case True{}:
      {==}
    case False{}:
      %step_same(st, cs, pn, eb)
        : {K.walk(fuel, cut(cs, pn), eb, K.step(cut(cs, pn), eb, st)) == K.walk(fuel, full(cs), eb, _) : K.State}
      ih

def walk_same(fuel, cs, pn, eb, st):
  match fuel:
    case 0n:
      {==}
    case 1n+(+f):
      more_same(K.walk.done(st), f, cs, pn, eb, st, walk_same(f, cs, pn, eb, K.step(cut(cs, pn), eb, st)))

# LAW: a finished walk is judged alike, with the README beside its entry
law made_same:
  for st: K.State
  for +cs: List<&2, K.Source>
  for +pn: L.Pins
  for +entry: String
  {K.made.all(cut(cs, pn), entry, st) == K.made.all(full(cs), entry, st) : K.Walked}

def made_same(st, cs, pn, entry):
  match st:
    case K.State{+seen, +out, stop, +queue}:
      match stop:
        case K.Going{}:
          %finds_same(cs, pn, K.readme(entry))
            : {K.readme.put(K.find(cut(cs, pn), K.readme(entry)), K.readme(entry), entry, seen, out, queue)
              == K.readme.put(_, K.readme(entry), entry, seen, out, queue) : K.Walked}
          {==}
        case K.Missing{_at}:
          {==}
        case K.Climbs{_at}:
          {==}
        case K.Asking{_at}:
          {==}
        case K.Spent{}:
          {==}
        case K.Unnamed{_nv}:
          {==}

def Laws.member_walked_as_added(fuel, entry, cs, pn):
  %walk_same(fuel, cs, pn, P.base(entry), K.start(entry))
    : {K.of.tree(fuel, entry, cut(cs, pn)) == K.made.all(full(cs), entry, _) : K.Walked}
  made_same(K.walk(fuel, cut(cs, pn), P.base(entry), K.start(entry)), cs, pn, entry)

def Laws.joint_walks_listed(book, spec, fs, files, es):
  %Equal.sym(WWorkspace.Read, WWorkspace.spec.of(Book.text(book)), WWorkspace.Root{spec}, es)
    : {J.joint.spec(_, book, fs, J.tree(fs, files))
      == J.joint.members(WWorkspace.members(spec, WWorkspace.root.of(Book.text(book)), J.ledgers(fs)), book, fs,
        J.tree(fs, files)) : J.Joint}
  {==}

def Laws.moved_walks_listed(_jj, _fs, _listed, _walked, _args, _ledger, _listing, _replies, _ups):
  {==}

def Laws.doctor_walks_listed(_book, _found, _fs, _lock):
  {==}
