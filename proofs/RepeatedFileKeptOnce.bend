# proofs of laws/RepeatedFileKeptOnce.bend
import Base
import ../src/check/eq.bend as Eq
import ../src/check/str.bend as Str
import ../src/pkg/pkg.bend as K
import ../laws/RepeatedFileKeptOnce.bend as Laws

# LAW: one step of the deduplication, with the branch the pick takes given as
# a parameter and the equation that put it there given alongside, since a
# match may not scrutinise a computed value
law dedup_dup.arm:
  for +f: K.Item
  for b: K.Item
  for t: List<&2, K.Item>
  for bb: Bool
  for eb: {String.eq(K.file.at(f), K.file.at(b)) == bb : Bool}
  {K.dedup.head(f, K.dedup.pick(bb, f, b <> t)) == K.dedup.pick(bb, f, b <> t)
    : List<&2, K.Item>}

def dedup_dup.arm(f, b, t, bb, eb):
  match bb:
    case True{}:
      Equal.cong(Bool, List<&2, K.Item>, x => K.dedup.pick(x, f, b <> t),
        String.eq(K.file.at(f), K.file.at(b)), True{}, eb)
    case False{}:
      Equal.cong(Bool, List<&2, K.Item>,
        x => K.dedup.pick(x, f, f <> (b <> t)),
        String.eq(K.file.at(f), K.file.at(f)), True{},
        Eq.string_eq_self(K.file.at(f)))

# LAW: offering the same file to a deduplicated list twice changes nothing
law dedup_dup.head:
  for +f: K.Item
  for r: List<&2, K.Item>
  {K.dedup.head(f, K.dedup.head(f, r)) == K.dedup.head(f, r)
    : List<&2, K.Item>}

def dedup_dup.head(f, r):
  match r:
    case []:
      Equal.cong(Bool, List<&2, K.Item>, x => K.dedup.pick(x, f, [f]),
        String.eq(K.file.at(f), K.file.at(f)), True{},
        Eq.string_eq_self(K.file.at(f)))
    case +b <> t:
      dedup_dup.arm(f, b, t, String.eq(K.file.at(f), K.file.at(b)), {==})

def Laws.dedup_dup(f, t):
  dedup_dup.head(f, K.dedup(t))

# a comparison that is a tie is at most a tie
law le.of_eq.go:
  for c: Cmp
  for e: {Cmp.is_eq(c) == True{} : Bool}
  {Cmp.is_le(c) == True{} : Bool}

def le.of_eq.go(c, e):
  match c:
    case LT{}:
      {==}
    case EQ{}:
      {==}
    case GT{}:
      Eq.bit.absurd(&2, {Cmp.is_le(GT{}) == True{} : Bool}, e)

# so paths that are equal sit at most one way
law le.of_eq:
  for +a: String
  for +b: String
  for e: {String.eq(a, b) == True{} : Bool}
  {String.is_le(a, b) == True{} : Bool}

def le.of_eq(a, b, e):
  le.of_eq.go(String.order(a, b),
    Equal.trans(Bool, Cmp.is_eq(String.order(a, b)), String.eq(a, b), True{},
      Equal.sym(Bool, String.eq(a, b), Cmp.is_eq(String.order(a, b)), Eq.string_eq_order(a, b)), e))

# and paths that do not are not equal
law ne.of_le:
  for +a: String
  for +b: String
  for +le: {String.is_le(a, b) == False{} : Bool}
  for q: Bool
  for eq: {String.eq(a, b) == q : Bool}
  {String.eq(a, b) == False{} : Bool}

def ne.of_le(a, b, le, q, eq):
  match q:
    case False{}:
      eq
    case True{}:
      Eq.bit.absurd(&2, {String.eq(a, b) == False{} : Bool},
        Equal.trans(Bool, False{}, String.is_le(a, b), True{},
          Equal.sym(Bool, String.is_le(a, b), False{}, le), le.of_eq(a, b, eq)))

# the list `dedup` makes begins with a file of the first one's path
def Heads(h: K.Item, fs: List<&2, K.Item>) -> Type:
  match fs:
    case []:
      {True{} == False{} : Bool}
    case d <> _ds:
      {K.file.at(d) == K.file.at(h) : String}

# one step of it
law heads.head:
  for +h: K.Item
  for r: List<&2, K.Item>
  Heads(h, K.dedup.head(h, r))

law heads.pick:
  for +h: K.Item
  for +b: K.Item
  for t: List<&2, K.Item>
  for same: Bool
  for es: {String.eq(K.file.at(h), K.file.at(b)) == same : Bool}
  Heads(h, K.dedup.pick(same, h, b <> t))

def heads.pick(h, b, _t, same, es):
  match same:
    case True{}:
      Equal.sym(String, K.file.at(h), K.file.at(b), Str.string_eq_true(K.file.at(h), K.file.at(b), es))
    case False{}:
      {==}

def heads.head(h, r):
  match r:
    case []:
      {==}
    case +b <> t:
      heads.pick(h, b, t, String.eq(K.file.at(h), K.file.at(b)), {==})

# a file that sits at most where one path does, into a list beginning there
law into.at:
  for +x: K.Item
  for +h: K.Item
  for fs: List<&2, K.Item>
  for hd: Heads(h, fs)
  for +le: {K.file.le(x, h) == True{} : Bool}
  {K.ins.kept(fs, x) == K.dedup.head(x, fs) : List<&2, K.Item>}

def into.at(x, h, fs, hd, le):
  match fs:
    case []:
      Eq.bit.absurd2(&2, {K.ins.kept([], x) == K.dedup.head(x, []) : List<&2, K.Item>}, hd)
    case +d <> +ds:
      +at : {K.file.le(x, d) == True{} : Bool} =
        Equal.trans(Bool, K.file.le(x, d), K.file.le(x, h), True{},
          Equal.cong(String, Bool, p => String.is_le(K.file.at(x), p), K.file.at(d), K.file.at(h), hd), le)
      %Equal.sym(Bool, K.file.le(x, d), True{}, at)
        : {K.ins.kept.put(_, x, d, ds, _u => K.ins.kept(ds, x)) == K.dedup.head(x, d <> ds) : List<&2, K.Item>}
      {==}

# a file that sits past the first, whichever way round it and the deduplicated
# rest are put together
law into.past:
  for +x: K.Item
  for +h: K.Item
  for +le: {K.file.le(x, h) == False{} : Bool}
  for +ne: {String.eq(K.file.at(h), K.file.at(x)) == False{} : Bool}
  for fs: List<&2, K.Item>
  {K.dedup.head(h, K.ins.kept(fs, x)) == K.ins.kept(K.dedup.head(h, fs), x) : List<&2, K.Item>}

# the deduplicated rest begins with the first one's path: the first is
# dropped, before the file is put in and after
law past.same:
  for +x: K.Item
  for +h: K.Item
  for +d: K.Item
  for +ds: List<&2, K.Item>
  for +le: {K.file.le(x, d) == False{} : Bool}
  for +es: {String.eq(K.file.at(h), K.file.at(d)) == True{} : Bool}
  {K.dedup.head(h, K.ins.kept(d <> ds, x)) == K.ins.kept(d <> ds, x) : List<&2, K.Item>}

def past.same(x, h, d, ds, le, es):
  %Equal.sym(Bool, K.file.le(x, d), False{}, le)
    : {K.dedup.head(h, K.ins.kept.put(_, x, d, ds, _u => K.ins.kept(ds, x)))
        == K.ins.kept.put(_, x, d, ds, _u => K.ins.kept(ds, x)) : List<&2, K.Item>}
  %Equal.sym(Bool, String.eq(K.file.at(h), K.file.at(d)), True{}, es)
    : {K.dedup.pick(_, h, d <> K.ins.kept(ds, x)) == d <> K.ins.kept(ds, x) : List<&2, K.Item>}
  {==}

# the file sits at most where the rest's first does, which then has another
# path than the first one's
law past.before:
  for +x: K.Item
  for +h: K.Item
  for +d: K.Item
  for +ds: List<&2, K.Item>
  for +ne: {String.eq(K.file.at(h), K.file.at(x)) == False{} : Bool}
  for +es: {String.eq(K.file.at(h), K.file.at(d)) == False{} : Bool}
  for same: Bool
  for +eq: {String.eq(K.file.at(x), K.file.at(d)) == same : Bool}
  {K.dedup.head(h, K.dedup.pick(same, x, d <> ds)) == h <> K.dedup.pick(same, x, d <> ds)
    : List<&2, K.Item>}

def past.before(x, h, d, ds, ne, es, same, eq):
  match same:
    case True{}:
      %Equal.sym(Bool, String.eq(K.file.at(h), K.file.at(d)), False{}, es)
        : {K.dedup.pick(_, h, d <> ds) == h <> (d <> ds) : List<&2, K.Item>}
      {==}
    case False{}:
      %Equal.sym(Bool, String.eq(K.file.at(h), K.file.at(x)), False{}, ne)
        : {K.dedup.pick(_, h, x <> (d <> ds)) == h <> (x <> (d <> ds)) : List<&2, K.Item>}
      {==}

# the rest's first has another path: the first one stays in front
law past.other:
  for +x: K.Item
  for +h: K.Item
  for +d: K.Item
  for +ds: List<&2, K.Item>
  for +ne: {String.eq(K.file.at(h), K.file.at(x)) == False{} : Bool}
  for +es: {String.eq(K.file.at(h), K.file.at(d)) == False{} : Bool}
  for low: Bool
  for +el: {K.file.le(x, d) == low : Bool}
  {K.dedup.head(h, K.ins.kept.put(low, x, d, ds, _u => K.ins.kept(ds, x)))
    == h <> K.ins.kept.put(low, x, d, ds, _u => K.ins.kept(ds, x)) : List<&2, K.Item>}

def past.other(x, h, d, ds, ne, es, low, el):
  match low:
    case True{}:
      past.before(x, h, d, ds, ne, es, String.eq(K.file.at(x), K.file.at(d)), {==})
    case False{}:
      %Equal.sym(Bool, String.eq(K.file.at(h), K.file.at(d)), False{}, es)
        : {K.dedup.pick(_, h, d <> K.ins.kept(ds, x)) == h <> (d <> K.ins.kept(ds, x)) : List<&2, K.Item>}
      {==}

# the two, by whether the first one's path is the rest's first
law past.head:
  for +x: K.Item
  for +h: K.Item
  for +le: {K.file.le(x, h) == False{} : Bool}
  for +ne: {String.eq(K.file.at(h), K.file.at(x)) == False{} : Bool}
  for +d: K.Item
  for +ds: List<&2, K.Item>
  for same: Bool
  for +es: {String.eq(K.file.at(h), K.file.at(d)) == same : Bool}
  {K.dedup.head(h, K.ins.kept(d <> ds, x)) == K.ins.kept(K.dedup.pick(same, h, d <> ds), x)
    : List<&2, K.Item>}

def past.head(x, h, le, ne, d, ds, same, es):
  match same:
    case True{}:
      +at : {K.file.le(x, d) == False{} : Bool} =
        Equal.trans(Bool, K.file.le(x, d), K.file.le(x, h), False{},
          Equal.cong(String, Bool, p => String.is_le(K.file.at(x), p), K.file.at(d), K.file.at(h),
            Equal.sym(String, K.file.at(h), K.file.at(d),
              Str.string_eq_true(K.file.at(h), K.file.at(d), es))), le)
      past.same(x, h, d, ds, at, es)
    case False{}:
      %Equal.sym(Bool, K.file.le(x, h), False{}, le)
        : {K.dedup.head(h, K.ins.kept(d <> ds, x))
            == K.ins.kept.put(_, x, h, d <> ds, _u => K.ins.kept(d <> ds, x)) : List<&2, K.Item>}
      past.other(x, h, d, ds, ne, es, K.file.le(x, d), {==})

def into.past(x, h, le, ne, fs):
  match fs:
    case []:
      %Equal.sym(Bool, K.file.le(x, h), False{}, le)
        : {K.dedup.head(h, [x]) == K.ins.kept.put(_, x, h, [], _u => [x]) : List<&2, K.Item>}
      %Equal.sym(Bool, String.eq(K.file.at(h), K.file.at(x)), False{}, ne)
        : {K.dedup.pick(_, h, [x]) == [h, x] : List<&2, K.Item>}
      {==}
    case +d <> +ds:
      past.head(x, h, le, ne, d, ds, String.eq(K.file.at(h), K.file.at(d)), {==})

# inserting and then dropping the repeats is dropping them and then inserting
law ins.dedup:
  for fs: List<&2, K.Item>
  for +x: K.Item
  {K.dedup(K.file.ins(fs, x)) == K.ins.kept(K.dedup(fs), x) : List<&2, K.Item>}

# by where the file sits against the first
law ins.dedup.arm:
  for +x: K.Item
  for +h: K.Item
  for +t: List<&2, K.Item>
  for low: Bool
  for +el: {K.file.le(x, h) == low : Bool}
  for +ih: {K.dedup(K.file.ins(t, x)) == K.ins.kept(K.dedup(t), x) : List<&2, K.Item>}
  {K.dedup(K.file.ins.put(low, x, h, t, K.file.ins(t, x))) == K.ins.kept(K.dedup.head(h, K.dedup(t)), x)
    : List<&2, K.Item>}

def ins.dedup.arm(x, h, t, low, el, ih):
  match low:
    case True{}:
      Equal.sym(List<&2, K.Item>, K.ins.kept(K.dedup.head(h, K.dedup(t)), x),
        K.dedup.head(x, K.dedup.head(h, K.dedup(t))),
        into.at(x, h, K.dedup.head(h, K.dedup(t)), heads.head(h, K.dedup(t)), el))
    case False{}:
      +ne : {String.eq(K.file.at(h), K.file.at(x)) == False{} : Bool} =
        Str.eq_flip(K.file.at(x), K.file.at(h),
          ne.of_le(K.file.at(x), K.file.at(h), el, String.eq(K.file.at(x), K.file.at(h)), {==}))
      %Equal.sym(List<&2, K.Item>, K.dedup(K.file.ins(t, x)), K.ins.kept(K.dedup(t), x), ih)
        : {K.dedup.head(h, _) == K.ins.kept(K.dedup.head(h, K.dedup(t)), x) : List<&2, K.Item>}
      into.past(x, h, el, ne, K.dedup(t))

def ins.dedup(fs, x):
  match fs:
    case []:
      {==}
    case +h <> +t:
      ins.dedup.arm(x, h, t, K.file.le(x, h), {==}, ins.dedup(t, x))

def Laws.kept_as_sorted(fs):
  match fs:
    case []:
      {==}
    case +h <> +t:
      %Equal.sym(List<&2, K.Item>, K.files.kept(t), K.files_of(t), Laws.kept_as_sorted(t))
        : {K.ins.kept(_, h) == K.files_of(h <> t) : List<&2, K.Item>}
      Equal.sym(List<&2, K.Item>, K.dedup(K.file.ins(K.file.sort(t), h)),
        K.ins.kept(K.dedup(K.file.sort(t)), h), ins.dedup(K.file.sort(t), h))
