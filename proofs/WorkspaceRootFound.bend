# proofs of laws/WorkspaceRootFound.bend
import Base
import ../src/check/eq.bend as Eq
import ../src/check/str.bend as Str
import ../src/ws/workspace.bend as WWorkspace
import ../src/ws/root.bend as RRoot
import ../src/ledger/manifest.bend as MM
import emerging-eztoml@0.11.0.0/main.bend as E
import ../laws/WorkspaceRootFound.bend as Laws
import ../laws/WorkspaceMembersChosen.bend as MC
import ../laws/defs/DirectorySplits.bend as D1
import ../laws/defs/LockInputs.bend as D2

# ---------------------------------------------------------------------------
# finding the root

# by induction on where ez runs: the directories above the parent, one
# segment further down, start with the parent
def Laws.asks_nearest(here):
  match here:
    case []:
      {==}
    case +hd <> +tl:
      Equal.cong(List<&2, RRoot.Ask>, List<&2, RRoot.Ask>,
        xs => List.append(&2, RRoot.Ask, RRoot.asks.under(hd, xs), [RRoot.Ask{[], hd <> tl}]),
        RRoot.asks(tl), RRoot.Ask{tl, []} <> Laws.asks.rest(tl), Laws.asks_nearest(tl))

# the top is put last, at the top and with a segment in front alike
def Laws.asks_top(here):
  match here:
    case []:
      {==}
    case _hd <> _tl:
      {==}

# a path compares equal to itself, segment by segment
def segs_eq_self(ds: List<&2, String>) -> {WWorkspace.segs.eq(ds, ds) == True{} : Bool}:
  match ds:
    case []:
      {==}
    case +hd <> +tl:
      Str.and_true(String.eq(hd, hd), WWorkspace.segs.eq(tl, tl), Eq.string_eq_self(hd), segs_eq_self(tl))

# where the brackets of two `and`s fall does not matter
def and_assoc(
  aa: Bool,
  bb: Bool,
  cc: Bool
) -> {Bool.and(aa, Bool.and(bb, cc)) == Bool.and(Bool.and(aa, bb), cc) : Bool}:
  match aa:
    case True{}:
      {==}
    case False{}:
      {==}

# the directories of two lists split where ez runs when those of each do
def splits_app(
  xs: List<&2, RRoot.Ask>,
  +ys: List<&2, RRoot.Ask>,
  +here: List<&2, String>
) -> {D1.splits(List.append(&2, RRoot.Ask, xs, ys), here)
    == Bool.and(D1.splits(xs, here), D1.splits(ys, here)) : Bool}:
  match xs:
    case []:
      {==}
    case RRoot.Ask{+ds, +rs} <> +xt:
      Equal.trans(Bool,
        Bool.and(WWorkspace.segs.eq(List.append(&2, String, ds, rs), here),
          D1.splits(List.append(&2, RRoot.Ask, xt, ys), here)),
        Bool.and(WWorkspace.segs.eq(List.append(&2, String, ds, rs), here),
          Bool.and(D1.splits(xt, here), D1.splits(ys, here))),
        Bool.and(Bool.and(WWorkspace.segs.eq(List.append(&2, String, ds, rs), here), D1.splits(xt, here)),
          D1.splits(ys, here)),
        Equal.cong(Bool, Bool, bb => Bool.and(WWorkspace.segs.eq(List.append(&2, String, ds, rs), here), bb),
          D1.splits(List.append(&2, RRoot.Ask, xt, ys), here),
          Bool.and(D1.splits(xt, here), D1.splits(ys, here)),
          splits_app(xt, ys, here)),
        and_assoc(WWorkspace.segs.eq(List.append(&2, String, ds, rs), here), D1.splits(xt, here),
          D1.splits(ys, here)))

# directories asked about from one segment further down split where ez runs
# when they split one segment further down
def splits_under(
  +hd: String,
  xs: List<&2, RRoot.Ask>,
  +tl: List<&2, String>
) -> {D1.splits(RRoot.asks.under(hd, xs), hd <> tl) == D1.splits(xs, tl) : Bool}:
  match xs:
    case []:
      {==}
    case RRoot.Ask{+ds, +rs} <> +xt:
      Equal.trans(Bool,
        Bool.and(Bool.and(String.eq(hd, hd), WWorkspace.segs.eq(List.append(&2, String, ds, rs), tl)),
          D1.splits(RRoot.asks.under(hd, xt), hd <> tl)),
        Bool.and(WWorkspace.segs.eq(List.append(&2, String, ds, rs), tl),
          D1.splits(RRoot.asks.under(hd, xt), hd <> tl)),
        Bool.and(WWorkspace.segs.eq(List.append(&2, String, ds, rs), tl), D1.splits(xt, tl)),
        Equal.cong(Bool, Bool,
          bb => Bool.and(Bool.and(bb, WWorkspace.segs.eq(List.append(&2, String, ds, rs), tl)),
            D1.splits(RRoot.asks.under(hd, xt), hd <> tl)),
          String.eq(hd, hd), True{}, Eq.string_eq_self(hd)),
        Equal.cong(Bool, Bool, bb => Bool.and(WWorkspace.segs.eq(List.append(&2, String, ds, rs), tl), bb),
          D1.splits(RRoot.asks.under(hd, xt), hd <> tl), D1.splits(xt, tl),
          splits_under(hd, xt, tl)))

# by induction on where ez runs: the directories above the parent split
# there, one segment further down, and the top is the whole path above it
def Laws.asks_split(here):
  match here:
    case []:
      {==}
    case +hd <> +tl:
      Equal.trans(Bool,
        D1.splits(List.append(&2, RRoot.Ask, RRoot.asks.under(hd, RRoot.asks(tl)), [RRoot.Ask{[], hd <> tl}]),
            hd <> tl),
        Bool.and(D1.splits(RRoot.asks.under(hd, RRoot.asks(tl)), hd <> tl),
          D1.splits([RRoot.Ask{[], hd <> tl}], hd <> tl)),
        True{},
        splits_app(RRoot.asks.under(hd, RRoot.asks(tl)), [RRoot.Ask{[], hd <> tl}], hd <> tl),
        Str.and_true(D1.splits(RRoot.asks.under(hd, RRoot.asks(tl)), hd <> tl),
          D1.splits([RRoot.Ask{[], hd <> tl}], hd <> tl),
          Equal.trans(Bool, D1.splits(RRoot.asks.under(hd, RRoot.asks(tl)), hd <> tl),
            D1.splits(RRoot.asks(tl), tl), True{},
            splits_under(hd, RRoot.asks(tl), tl), Laws.asks_split(tl)),
          Str.and_true(WWorkspace.segs.eq(hd <> tl, hd <> tl), True{}, segs_eq_self(hd <> tl), {==})))

def Laws.root_skips_none(_ds, _rs, _ups):
  {==}

# whether a ledger's workspace was read
def root.is(rd: WWorkspace.Read) -> Bool:
  match rd:
    case WWorkspace.Root{_spec}:
      True{}
    case WWorkspace.Lone{}:
      False{}
    case WWorkspace.Bad{_why}:
      False{}

# a table read, without what it shares
def root.bare(rd: WWorkspace.Read) -> WWorkspace.Read:
  match rd:
    case WWorkspace.Root{spec}:
      WWorkspace.Spec{es, ex, _sh} = spec
      WWorkspace.Root{WWorkspace.Spec{es, ex, []}}
    case WWorkspace.Lone{}:
      WWorkspace.Lone{}
    case WWorkspace.Bad{why}:
      WWorkspace.Bad{why}

# a ledger that parses is read for its table
def sound_text(
  +tt: String,
  +ds: List<&2, String>,
  +rs: List<&2, String>,
  +rest: RRoot.Found,
  ep: {WWorkspace.unparsed(tt) == "" : String}
) -> {RRoot.root.text(String.is_empty(WWorkspace.unparsed(tt)), tt, ds, rs, rest)
    == RRoot.root.read(WWorkspace.spec.of(tt), WWorkspace.bare.of(tt), ds, rs, rest) : RRoot.Found}:
  Equal.cong(String, RRoot.Found, ss => RRoot.root.text(String.is_empty(ss), tt, ds, rs, rest),
    WWorkspace.unparsed(tt), "", ep)

# and one that does not parse, for whether it declares a workspace
def unsound_text(
  +tt: String,
  +ds: List<&2, String>,
  +rs: List<&2, String>,
  +rest: RRoot.Found,
  +ch: Char,
  +more: String,
  ep: {WWorkspace.unparsed(tt) == SCon{ch, more} : String}
) -> {RRoot.root.text(String.is_empty(WWorkspace.unparsed(tt)), tt, ds, rs, rest)
    == RRoot.root.broken(WWorkspace.declares(tt), ds, rs, WWorkspace.unparsed(tt), rest) : RRoot.Found}:
  Equal.cong(String, RRoot.Found, ss => RRoot.root.text(String.is_empty(ss), tt, ds, rs, rest),
    WWorkspace.unparsed(tt), SCon{ch, more}, ep)

# a ledger that does not parse, its reason and whether it declares a workspace
# both named
def unsound_read(
  +tt: String,
  +ds: List<&2, String>,
  +rs: List<&2, String>,
  +rest: RRoot.Found,
  +ch: Char,
  +more: String,
  +declared: Bool,
  +ep: {WWorkspace.unparsed(tt) == SCon{ch, more} : String},
  ed: {WWorkspace.declares(tt) == declared : Bool}
) -> {RRoot.root.text(String.is_empty(WWorkspace.unparsed(tt)), tt, ds, rs, rest)
    == RRoot.root.broken(declared, ds, rs, SCon{ch, more}, rest) : RRoot.Found}:
  Equal.trans(RRoot.Found,
    RRoot.root.text(String.is_empty(WWorkspace.unparsed(tt)), tt, ds, rs, rest),
    RRoot.root.broken(WWorkspace.declares(tt), ds, rs, WWorkspace.unparsed(tt), rest),
    RRoot.root.broken(declared, ds, rs, SCon{ch, more}, rest),
    unsound_text(tt, ds, rs, rest, ch, more, ep),
    Equal.trans(RRoot.Found,
      RRoot.root.broken(WWorkspace.declares(tt), ds, rs, WWorkspace.unparsed(tt), rest),
      RRoot.root.broken(declared, ds, rs, WWorkspace.unparsed(tt), rest),
      RRoot.root.broken(declared, ds, rs, SCon{ch, more}, rest),
      Equal.cong(Bool, RRoot.Found, bb => RRoot.root.broken(bb, ds, rs, WWorkspace.unparsed(tt), rest),
        WWorkspace.declares(tt), declared, ed),
      Equal.cong(String, RRoot.Found, ss => RRoot.root.broken(declared, ds, rs, ss, rest),
        WWorkspace.unparsed(tt), SCon{ch, more}, ep)))

def Laws.root_skips_lone(ds, rs, tt, ups, ep, ev):
  Equal.trans(RRoot.Found,
    RRoot.root.text(String.is_empty(WWorkspace.unparsed(tt)), tt, ds, rs, RRoot.root.go(ups)),
    RRoot.root.read(WWorkspace.spec.of(tt), WWorkspace.bare.of(tt), ds, rs, RRoot.root.go(ups)),
    RRoot.root.go(ups),
    sound_text(tt, ds, rs, RRoot.root.go(ups), ep),
    Equal.cong(WWorkspace.Read, RRoot.Found,
      rd => RRoot.root.read(rd, WWorkspace.bare.of(tt), ds, rs, RRoot.root.go(ups)),
      WWorkspace.spec.of(tt), WWorkspace.Lone{}, ev))

# a ledger whose table cannot be read is refused or passed by, as the
# directory is spared
def bad_text(
  +tt: String,
  +ds: List<&2, String>,
  +rs: List<&2, String>,
  +rest: RRoot.Found,
  +why: String,
  +out: Bool,
  ep: {WWorkspace.unparsed(tt) == "" : String},
  ev: {WWorkspace.spec.of(tt) == WWorkspace.Bad{why} : WWorkspace.Read},
  el: {RRoot.spared(WWorkspace.bare.of(tt), rs) == out : Bool}
) -> {RRoot.root.text(String.is_empty(WWorkspace.unparsed(tt)), tt, ds, rs, rest)
    == RRoot.root.bad(out, why, rest) : RRoot.Found}:
  Equal.trans(RRoot.Found,
    RRoot.root.text(String.is_empty(WWorkspace.unparsed(tt)), tt, ds, rs, rest),
    RRoot.root.read(WWorkspace.spec.of(tt), WWorkspace.bare.of(tt), ds, rs, rest),
    RRoot.root.bad(out, why, rest),
    sound_text(tt, ds, rs, rest, ep),
    Equal.trans(RRoot.Found,
      RRoot.root.read(WWorkspace.spec.of(tt), WWorkspace.bare.of(tt), ds, rs, rest),
      RRoot.root.bad(RRoot.spared(WWorkspace.bare.of(tt), rs), why, rest),
      RRoot.root.bad(out, why, rest),
      Equal.cong(WWorkspace.Read, RRoot.Found, rd => RRoot.root.read(rd, WWorkspace.bare.of(tt), ds, rs, rest),
        WWorkspace.spec.of(tt), WWorkspace.Bad{why}, ev),
      Equal.cong(Bool, RRoot.Found, bb => RRoot.root.bad(bb, why, rest), RRoot.spared(WWorkspace.bare.of(tt), rs),
        out, el)))

def Laws.root_bad_refuses(ds, rs, tt, ups, why, ep, ev, el):
  bad_text(tt, ds, rs, RRoot.root.go(ups), why, False{}, ep, ev, el)

def Laws.root_bad_passes_by(ds, rs, tt, ups, why, ep, ev, el):
  bad_text(tt, ds, rs, RRoot.root.go(ups), why, True{}, ep, ev, el)

def Laws.root_never_spared(bare):
  match bare:
    case WWorkspace.Lone{}:
      {==}
    case WWorkspace.Bad{_why}:
      {==}
    case WWorkspace.Root{spec}:
      match spec:
        case WWorkspace.Spec{_es, _ex, _sh}:
          {==}

def Laws.unread_members_spare_none(_why, _rs):
  {==}

def Laws.read_members_spare(_es, _ex, _sh, _rs):
  {==}

# a table read with these entries, exclusions and shared dependencies
def table.read(es: List<&2, WWorkspace.Entry>, ex: List<&2, List<&2, String>>, sh: List<&2, MM.Dep>) -> WWorkspace.Read:
  WWorkspace.Root{WWorkspace.Spec{es, ex, sh}}

# the same once both arrays are judged: what is refused is refused whatever
# the table shares
def bare_clean(
  members: Bool,
  exclude: Bool,
  +mm: List<&2, String>,
  +xx: List<&2, String>,
  +sh2: List<&2, MM.Dep>,
  +es: List<&2, WWorkspace.Entry>,
  +ex: List<&2, List<&2, String>>,
  +sh: List<&2, MM.Dep>,
  ev: {WWorkspace.table.clean(members, exclude, mm, xx, sh2) == table.read(es, ex, sh) : WWorkspace.Read}
) -> {WWorkspace.table.clean(members, exclude, mm, xx, []) == table.read(es, ex, []) : WWorkspace.Read}:
  match members:
    case False{}:
      Eq.bit.absurd(&2,
        {WWorkspace.table.clean(False{}, exclude, mm, xx, []) == WWorkspace.Root{WWorkspace.Spec{es, ex, []}}
          : WWorkspace.Read},
        Equal.cong(WWorkspace.Read, Bool, rd => root.is(rd), WWorkspace.table.clean(False{}, exclude, mm, xx, sh2),
          WWorkspace.Root{WWorkspace.Spec{es, ex, sh}}, ev))
    case True{}:
      match exclude:
        case False{}:
          Eq.bit.absurd(&2,
            {WWorkspace.table.clean(True{}, False{}, mm, xx, []) == WWorkspace.Root{WWorkspace.Spec{es, ex, []}}
              : WWorkspace.Read},
            Equal.cong(WWorkspace.Read, Bool, rd => root.is(rd), WWorkspace.table.clean(True{}, False{}, mm, xx, sh2),
              WWorkspace.Root{WWorkspace.Spec{es, ex, sh}}, ev))
        case True{}:
          Equal.cong(WWorkspace.Read, WWorkspace.Read, rd => root.bare(rd),
            WWorkspace.table.clean(True{}, True{}, mm, xx, sh2), WWorkspace.Root{WWorkspace.Spec{es, ex, sh}}, ev)

# a table read whole, its members and exclude alone, once both arrays are named
def bare_arrays(
  ms: Maybe<&2, List<&2, String>>,
  xs: Maybe<&2, List<&2, String>>,
  +sh2: List<&2, MM.Dep>,
  +es: List<&2, WWorkspace.Entry>,
  +ex: List<&2, List<&2, String>>,
  +sh: List<&2, MM.Dep>,
  ev: {WWorkspace.table.go(ms, xs, sh2) == WWorkspace.Root{WWorkspace.Spec{es, ex, sh}} : WWorkspace.Read}
) -> {WWorkspace.table.go(ms, xs, []) == WWorkspace.Root{WWorkspace.Spec{es, ex, []}} : WWorkspace.Read}:
  match ms:
    case None{}:
      Eq.bit.absurd(&2,
        {WWorkspace.table.go(None{}, xs, []) == WWorkspace.Root{WWorkspace.Spec{es, ex, []}} : WWorkspace.Read},
        Equal.cong(WWorkspace.Read, Bool, rd => root.is(rd), WWorkspace.table.go(None{}, xs, sh2),
          WWorkspace.Root{WWorkspace.Spec{es, ex, sh}}, ev))
    case Some{+mm}:
      match xs:
        case None{}:
          Eq.bit.absurd(&2,
            {WWorkspace.table.go(Some{mm}, None{}, []) == WWorkspace.Root{WWorkspace.Spec{es, ex, []}}
              : WWorkspace.Read},
            Equal.cong(WWorkspace.Read, Bool, rd => root.is(rd), WWorkspace.table.go(Some{mm}, None{}, sh2),
              WWorkspace.Root{WWorkspace.Spec{es, ex, sh}}, ev))
        case Some{+xx}:
          bare_clean(WWorkspace.clean.all(mm), WWorkspace.clean.all(xx), mm, xx, sh2, es, ex, sh, ev)

# the same, of a whole table
def bare_table(
  +rows: List<&2, E.Val>,
  fine: Bool,
  +why: String,
  +es: List<&2, WWorkspace.Entry>,
  +ex: List<&2, List<&2, String>>,
  +sh: List<&2, MM.Dep>,
  ev: {WWorkspace.table.shared(fine, why, rows) == WWorkspace.Root{WWorkspace.Spec{es, ex, sh}} : WWorkspace.Read}
) -> {WWorkspace.bare.table(rows) == WWorkspace.Root{WWorkspace.Spec{es, ex, []}} : WWorkspace.Read}:
  match fine:
    case False{}:
      Eq.bit.absurd(&2,
        {WWorkspace.bare.table(rows) == WWorkspace.Root{WWorkspace.Spec{es, ex, []}} : WWorkspace.Read},
        Equal.cong(WWorkspace.Read, Bool, rd => root.is(rd), WWorkspace.table.shared(False{}, why, rows),
          WWorkspace.Root{WWorkspace.Spec{es, ex, sh}}, ev))
    case True{}:
      bare_arrays(WWorkspace.array(rows, "members"), WWorkspace.array(rows, "exclude"), WWorkspace.shared.rows(rows),
        es, ex, sh, ev)

# a workspace read, by what it holds
def table(
  es: List<&2, WWorkspace.Entry>,
  ex: List<&2, List<&2, String>>,
  sh: List<&2, MM.Dep>
) -> WWorkspace.Read:
  WWorkspace.Root{WWorkspace.Spec{es, ex, sh}}

# the same, of the table found or not
def bare_at(
  hit: Bool,
  +sub: List<&2, E.Val>,
  +es: List<&2, WWorkspace.Entry>,
  +ex: List<&2, List<&2, String>>,
  +sh: List<&2, MM.Dep>,
  +rest: WWorkspace.Read,
  +bare: WWorkspace.Read,
  ih: {rest == table(es, ex, sh) : WWorkspace.Read} -> {bare == table(es, ex, []) : WWorkspace.Read},
  ev: {WWorkspace.spec.at(hit, sub, rest) == WWorkspace.Root{WWorkspace.Spec{es, ex, sh}} : WWorkspace.Read}
) -> {WWorkspace.bare.at(hit, sub, bare) == WWorkspace.Root{WWorkspace.Spec{es, ex, []}} : WWorkspace.Read}:
  match hit:
    case False{}:
      ih(ev)
    case True{}:
      +why = WWorkspace.shared.why(sub)
      bare_table(sub, String.is_empty(why), why, es, ex, sh, ev)

# by induction on the document's rows
def bare_rows(
  rows: List<&2, E.Val>,
  +es: List<&2, WWorkspace.Entry>,
  +ex: List<&2, List<&2, String>>,
  +sh: List<&2, MM.Dep>,
  ev: {WWorkspace.spec.rows(rows) == WWorkspace.Root{WWorkspace.Spec{es, ex, sh}} : WWorkspace.Read}
) -> {WWorkspace.bare.rows(rows) == WWorkspace.Root{WWorkspace.Spec{es, ex, []}} : WWorkspace.Read}:
  match rows:
    case []:
      Eq.bit.absurd(&2,
        {WWorkspace.bare.rows([]) == WWorkspace.Root{WWorkspace.Spec{es, ex, []}} : WWorkspace.Read},
        Equal.cong(WWorkspace.Read, Bool, rd => root.is(rd), WWorkspace.Lone{},
          WWorkspace.Root{WWorkspace.Spec{es, ex, sh}}, ev))
    case hd <> +tl:
      match hd:
        case E.VPair{+name, val}:
          match val:
            case E.VHead{_path, +sub}:
              bare_at(String.eq(name, "workspace"), sub, es, ex, sh, WWorkspace.spec.rows(tl),
                WWorkspace.bare.rows(tl), e0 => bare_rows(tl, es, ex, sh, e0), ev)
            case E.VStr{_t}:
              bare_rows(tl, es, ex, sh, ev)
            case E.VSpan{_s, _n}:
              bare_rows(tl, es, ex, sh, ev)
            case E.VInt{_s, _d}:
              bare_rows(tl, es, ex, sh, ev)
            case E.VFlo{_s, _t}:
              bare_rows(tl, es, ex, sh, ev)
            case E.VBool{_b}:
              bare_rows(tl, es, ex, sh, ev)
            case E.VWhen{_w}:
              bare_rows(tl, es, ex, sh, ev)
            case E.VArr{_i}:
              bare_rows(tl, es, ex, sh, ev)
            case E.VInl{_r}:
              bare_rows(tl, es, ex, sh, ev)
            case E.VAot{_p, _r}:
              bare_rows(tl, es, ex, sh, ev)
            case E.VAots{_p, _e}:
              bare_rows(tl, es, ex, sh, ev)
            case E.VPair{_n, _v}:
              bare_rows(tl, es, ex, sh, ev)
        case E.VStr{_t}:
          bare_rows(tl, es, ex, sh, ev)
        case E.VSpan{_s, _n}:
          bare_rows(tl, es, ex, sh, ev)
        case E.VInt{_s, _d}:
          bare_rows(tl, es, ex, sh, ev)
        case E.VFlo{_s, _t}:
          bare_rows(tl, es, ex, sh, ev)
        case E.VBool{_b}:
          bare_rows(tl, es, ex, sh, ev)
        case E.VWhen{_w}:
          bare_rows(tl, es, ex, sh, ev)
        case E.VArr{_i}:
          bare_rows(tl, es, ex, sh, ev)
        case E.VInl{_r}:
          bare_rows(tl, es, ex, sh, ev)
        case E.VHead{_p, _r}:
          bare_rows(tl, es, ex, sh, ev)
        case E.VAot{_p, _r}:
          bare_rows(tl, es, ex, sh, ev)
        case E.VAots{_p, _e}:
          bare_rows(tl, es, ex, sh, ev)

def Laws.bare_reads_members(tt, es, ex, sh, ev):
  bare_rows(E.root(E.parse(tt)), es, ex, sh, ev)

def Laws.root_unparsed_refuses(ds, hd, tl, tt, ups, ch, more, ep, ed):
  unsound_read(tt, ds, hd <> tl, RRoot.root.go(ups), ch, more, True{}, ep, ed)

def Laws.root_unparsed_own(ds, tt, ups, ch, more, ep, ed):
  unsound_read(tt, ds, [], RRoot.root.go(ups), ch, more, True{}, ep, ed)

def Laws.root_unparsed_undeclared(ds, rs, tt, ups, ch, more, ep, ed):
  unsound_read(tt, ds, rs, RRoot.root.go(ups), ch, more, False{}, ep, ed)

# anything or true is true
def or_true(x: Bool) -> {Bool.or(x, True{}) == True{} : Bool}:
  match x:
    case True{}:
      {==}
    case False{}:
      {==}

def Laws.declares_header(_inside, _rest, _tl):
  {==}

def Laws.declares_key(_rest, _tl):
  {==}

def Laws.declares_no_key_in_table(_rest):
  {==}

def Laws.declares_past_header(inside, _name, tl, ev):
  match inside:
    case True{}:
      ev
    case False{}:
      ev

def Laws.declares_reads_on(inside, hd, tl, ev):
  %Equal.sym(Bool, WWorkspace.declares.from(tl,
      Bool.or(inside, String.starts_with(WWorkspace.squeeze(hd), "["))), True{}, ev)
    : {Bool.or(WWorkspace.declares.line(inside, WWorkspace.squeeze(hd)), _) == True{} : Bool}
  or_true(WWorkspace.declares.line(inside, WWorkspace.squeeze(hd)))

# a table that reads claims the directory, or goes on as its entries' doubt
# says
def claim_text(
  +tt: String,
  +ds: List<&2, String>,
  +rs: List<&2, String>,
  +rest: RRoot.Found,
  +es: List<&2, WWorkspace.Entry>,
  +ex: List<&2, List<&2, String>>,
  +sh: List<&2, MM.Dep>,
  +hit: Bool,
  ep: {WWorkspace.unparsed(tt) == "" : String},
  ev: {WWorkspace.spec.of(tt) == WWorkspace.Root{WWorkspace.Spec{es, ex, sh}} : WWorkspace.Read},
  ec: {RRoot.claims(WWorkspace.Spec{es, ex, sh}, rs) == hit : Bool}
) -> {RRoot.root.text(String.is_empty(WWorkspace.unparsed(tt)), tt, ds, rs, rest)
    == RRoot.root.claim(hit, ds, rs,
      RRoot.root.doubt(WWorkspace.doubt(es, rs), rest)) : RRoot.Found}:
  +on = RRoot.root.doubt(WWorkspace.doubt(es, rs), rest)
  Equal.trans(RRoot.Found,
    RRoot.root.text(String.is_empty(WWorkspace.unparsed(tt)), tt, ds, rs, rest),
    RRoot.root.read(WWorkspace.spec.of(tt), WWorkspace.bare.of(tt), ds, rs, rest),
    RRoot.root.claim(hit, ds, rs, on),
    sound_text(tt, ds, rs, rest, ep),
    Equal.trans(RRoot.Found,
      RRoot.root.read(WWorkspace.spec.of(tt), WWorkspace.bare.of(tt), ds, rs, rest),
      RRoot.root.claim(RRoot.claims(WWorkspace.Spec{es, ex, sh}, rs), ds, rs, on),
      RRoot.root.claim(hit, ds, rs, on),
      Equal.cong(WWorkspace.Read, RRoot.Found, rd => RRoot.root.read(rd, WWorkspace.bare.of(tt), ds, rs, rest),
        WWorkspace.spec.of(tt), WWorkspace.Root{WWorkspace.Spec{es, ex, sh}}, ev),
      Equal.cong(Bool, RRoot.Found, bb => RRoot.root.claim(bb, ds, rs, on),
        RRoot.claims(WWorkspace.Spec{es, ex, sh}, rs), hit, ec)))

def Laws.root_claims_it(ds, rs, tt, ups, spec, ep, ev, ec):
  match spec:
    case WWorkspace.Spec{+es, +ex, +sh}:
      claim_text(tt, ds, rs, RRoot.root.go(ups), es, ex, sh, True{}, ep, ev, ec)

# a directory not claimed goes on as the doubt is named
def doubted(
  +tt: String,
  +ds: List<&2, String>,
  +rs: List<&2, String>,
  +rest: RRoot.Found,
  +es: List<&2, WWorkspace.Entry>,
  +ex: List<&2, List<&2, String>>,
  +sh: List<&2, MM.Dep>,
  +bad: Maybe<&2, String>,
  ep: {WWorkspace.unparsed(tt) == "" : String},
  ev: {WWorkspace.spec.of(tt) == WWorkspace.Root{WWorkspace.Spec{es, ex, sh}} : WWorkspace.Read},
  ec: {RRoot.claims(WWorkspace.Spec{es, ex, sh}, rs) == False{} : Bool},
  ed: {WWorkspace.doubt(es, rs) == bad : Maybe<&2, String>}
) -> {RRoot.root.text(String.is_empty(WWorkspace.unparsed(tt)), tt, ds, rs, rest)
    == RRoot.root.doubt(bad, rest) : RRoot.Found}:
  Equal.trans(RRoot.Found,
    RRoot.root.text(String.is_empty(WWorkspace.unparsed(tt)), tt, ds, rs, rest),
    RRoot.root.doubt(WWorkspace.doubt(es, rs), rest),
    RRoot.root.doubt(bad, rest),
    claim_text(tt, ds, rs, rest, es, ex, sh, False{}, ep, ev, ec),
    Equal.cong(Maybe<&2, String>, RRoot.Found, ss => RRoot.root.doubt(ss, rest), WWorkspace.doubt(es, rs), bad, ed))

def Laws.root_passes_by(ds, rs, tt, ups, es, ex, sh, ep, ev, ec, ed):
  doubted(tt, ds, rs, RRoot.root.go(ups), es, ex, sh, None{}, ep, ev, ec, ed)

def Laws.root_doubt_refuses(ds, rs, tt, ups, es, ex, sh, bad, ep, ev, ec, ed):
  doubted(tt, ds, rs, RRoot.root.go(ups), es, ex, sh, Some{bad}, ep, ev, ec, ed)

# what an entry names before a bad segment is what stands before it
def literal_named(
  named: List<&2, String>,
  +bad: String,
  +more: List<&2, String>,
  +en: {WWorkspace.segs.ok(named) == True{} : Bool},
  +eb: {WWorkspace.seg.ok(bad) == False{} : Bool}
) -> {WWorkspace.literal(List.append(&2, String, named, bad <> more)) == named : List<&2, String>}:
  match named:
    case []:
      Equal.cong(Bool, List<&2, String>, bb => WWorkspace.literal.put(bb, bad, WWorkspace.literal(more)),
        WWorkspace.seg.ok(bad), False{}, eb)
    case +hd <> +tl:
      Equal.trans(List<&2, String>,
        WWorkspace.literal.put(WWorkspace.seg.ok(hd), hd, WWorkspace.literal(List.append(&2, String, tl, bad <> more))),
        WWorkspace.literal.put(True{}, hd, WWorkspace.literal(List.append(&2, String, tl, bad <> more))),
        hd <> tl,
        Equal.cong(Bool, List<&2, String>,
          bb => WWorkspace.literal.put(bb, hd, WWorkspace.literal(List.append(&2, String, tl, bad <> more))),
          WWorkspace.seg.ok(hd), True{}, Eq.and.left(WWorkspace.seg.ok(hd), WWorkspace.segs.ok(tl), en)),
        Equal.cong(List<&2, String>, List<&2, String>, xs => hd <> xs,
          WWorkspace.literal(List.append(&2, String, tl, bad <> more)), tl,
          literal_named(tl, bad, more, Eq.and.right(WWorkspace.seg.ok(hd), WWorkspace.segs.ok(tl), en), eb)))

# a path starts every path below it
def starts_below(
  named: List<&2, String>,
  +below: List<&2, String>
) -> {WWorkspace.starts(named, List.append(&2, String, named, below)) == True{} : Bool}:
  match named:
    case []:
      {==}
    case +hd <> +tl:
      Str.and_true(String.eq(hd, hd), WWorkspace.starts(tl, List.append(&2, String, tl, below)),
        Eq.string_eq_self(hd), starts_below(tl, below))

# a path with a bad segment in it, after something or nothing, names no
# directory
def names_none(
  named: List<&2, String>,
  +bad: String,
  +more: List<&2, String>,
  +eb: {WWorkspace.seg.ok(bad) == False{} : Bool}
) -> {WWorkspace.dir.ok(List.append(&2, String, named, bad <> more)) == False{} : Bool}:
  match named:
    case []:
      MC.segs_bad([], bad, more, eb)
    case +hd <> +tl:
      MC.segs_bad(hd <> tl, bad, more, eb)

def Laws.meant_under_named(ee, named, bad, more, below, ed, en, eb):
  +ds = List.append(&2, String, named, bad <> more)
  +rs = List.append(&2, String, named, below)
  %Equal.sym(List<&2, String>, WWorkspace.entry.dir(ee), ds, ed)
    : {Bool.and(Bool.not(WWorkspace.dir.ok(_)), WWorkspace.starts(WWorkspace.literal(_), rs)) == True{} : Bool}
  %Equal.sym(Bool, WWorkspace.dir.ok(ds), False{}, names_none(named, bad, more, eb))
    : {Bool.and(Bool.not(_), WWorkspace.starts(WWorkspace.literal(ds), rs)) == True{} : Bool}
  %Equal.sym(List<&2, String>, WWorkspace.literal(ds), named, literal_named(named, bad, more, en, eb))
    : {WWorkspace.starts(_, rs) == True{} : Bool}
  starts_below(named, below)

# whether an entry was found
def found.is(bad: Maybe<&2, String>) -> Bool:
  WWorkspace.undoubted(bad)

# past one entry: it is not the one, since the whole leaves no doubt
def past_entry(
  hit: Bool,
  +text: String,
  +rest: Maybe<&2, String>,
  +tail: Maybe<&2, String>,
  +goal: Maybe<&2, String>,
  ih: {rest == None{} : Maybe<&2, String>} -> {tail == goal : Maybe<&2, String>},
  ev: {WWorkspace.doubt.at(hit, text, rest) == None{} : Maybe<&2, String>}
) -> {WWorkspace.doubt.at(hit, text, tail) == goal : Maybe<&2, String>}:
  match hit:
    case True{}:
      Eq.bit.absurd(&2, {Some{text} == goal : Maybe<&2, String>},
        Equal.cong(Maybe<&2, String>, Bool, bb => found.is(bb), Some{text}, None{}, ev))
    case False{}:
      ih(ev)

def Laws.doubt_found(before, ee, after, rs, eb, em):
  match before:
    case []:
      Equal.cong(Bool, Maybe<&2, String>,
        bb => WWorkspace.doubt.at(bb, WWorkspace.entry.text(ee), WWorkspace.doubt(after, rs)),
        WWorkspace.meant(ee, rs), True{}, em)
    case +hd <> +tl:
      past_entry(WWorkspace.meant(hd, rs), WWorkspace.entry.text(hd), WWorkspace.doubt(tl, rs),
        WWorkspace.doubt(List.append(&2, WWorkspace.Entry, tl, ee <> after), rs), Some{WWorkspace.entry.text(ee)},
        e0 => Laws.doubt_found(tl, ee, after, rs, e0, em), eb)

# an entry that names a directory is in no doubt
def clear_entry(
  +ee: WWorkspace.Entry,
  +rs: List<&2, String>,
  +tail: Maybe<&2, String>,
  ev: {WWorkspace.dir.ok(WWorkspace.entry.dir(ee)) == True{} : Bool},
  et: {tail == None{} : Maybe<&2, String>}
) -> {WWorkspace.doubt.at(WWorkspace.meant(ee, rs), WWorkspace.entry.text(ee), tail) == None{}
    : Maybe<&2, String>}:
  +lit = WWorkspace.starts(WWorkspace.literal(WWorkspace.entry.dir(ee)), rs)
  Equal.trans(Maybe<&2, String>,
    WWorkspace.doubt.at(WWorkspace.meant(ee, rs), WWorkspace.entry.text(ee), tail),
    tail,
    None{},
    Equal.cong(Bool, Maybe<&2, String>,
      bb => WWorkspace.doubt.at(Bool.and(Bool.not(bb), lit), WWorkspace.entry.text(ee), tail),
      WWorkspace.dir.ok(WWorkspace.entry.dir(ee)), True{}, ev),
    et)

def Laws.doubt_none(es, rs, ev):
  match es:
    case []:
      {==}
    case +hd <> +tl:
      clear_entry(hd, rs, WWorkspace.doubt(tl, rs),
        Eq.and.left(WWorkspace.dir.ok(WWorkspace.entry.dir(hd)), WWorkspace.entries.ok(tl), ev),
        Laws.doubt_none(tl, rs,
          Eq.and.right(WWorkspace.dir.ok(WWorkspace.entry.dir(hd)), WWorkspace.entries.ok(tl), ev)))

# a ledger that says nothing of a workspace leaves the search to the
# directories above
def quiet_read(
  rd: WWorkspace.Read,
  +bare: WWorkspace.Read,
  +ds: List<&2, String>,
  +rs: List<&2, String>,
  rest: RRoot.Found,
  ev: {D2.quiet.read(rd) == True{} : Bool}
) -> {RRoot.root.read(rd, bare, ds, rs, rest) == rest : RRoot.Found}:
  match rd:
    case WWorkspace.Lone{}:
      {==}
    case WWorkspace.Bad{why}:
      Eq.bit.absurd(&2, {RRoot.root.read(WWorkspace.Bad{why}, bare, ds, rs, rest) == rest : RRoot.Found}, ev)
    case WWorkspace.Root{spec}:
      Eq.bit.absurd(&2, {RRoot.root.read(WWorkspace.Root{spec}, bare, ds, rs, rest) == rest : RRoot.Found}, ev)

# and so does one that does not parse and declares none
def quiet_broken(
  declared: Bool,
  +ds: List<&2, String>,
  +rs: List<&2, String>,
  +bad: String,
  +rest: RRoot.Found,
  ev: {Bool.not(declared) == True{} : Bool}
) -> {RRoot.root.broken(declared, ds, rs, bad, rest) == rest : RRoot.Found}:
  match declared:
    case False{}:
      {==}
    case True{}:
      Eq.bit.absurd(&2, {RRoot.root.broken(True{}, ds, rs, bad, rest) == rest : RRoot.Found}, ev)

# either way the text is read
def quiet_text(
  parses: Bool,
  +tt: String,
  +ds: List<&2, String>,
  +rs: List<&2, String>,
  +rest: RRoot.Found,
  ev: {D2.quiet.text(parses, tt) == True{} : Bool}
) -> {RRoot.root.text(parses, tt, ds, rs, rest) == rest : RRoot.Found}:
  match parses:
    case True{}:
      quiet_read(WWorkspace.spec.of(tt), WWorkspace.bare.of(tt), ds, rs, rest, ev)
    case False{}:
      quiet_broken(WWorkspace.declares(tt), ds, rs, WWorkspace.unparsed(tt), rest, ev)

# and so does a directory with no ledger
def quiet_at(
  text: Maybe<&2, String>,
  +ds: List<&2, String>,
  +rs: List<&2, String>,
  rest: RRoot.Found,
  ev: {D2.quiet.one(text) == True{} : Bool}
) -> {RRoot.root.at(text, ds, rs, rest) == rest : RRoot.Found}:
  match text:
    case None{}:
      {==}
    case Some{+tt}:
      quiet_text(String.is_empty(WWorkspace.unparsed(tt)), tt, ds, rs, rest, ev)

# by induction on the directories read: each leaves the search to the rest
def Laws.root_none(ups, ev):
  match ups:
    case []:
      {==}
    case RRoot.Up{+ds, +rs, +tx} <> +tl:
      Equal.trans(RRoot.Found, RRoot.root.at(tx, ds, rs, RRoot.root.go(tl)), RRoot.root.go(tl), RRoot.Alone{},
        quiet_at(tx, ds, rs, RRoot.root.go(tl), Eq.and.left(D2.quiet.one(tx), D2.quiet(tl), ev)),
        Laws.root_none(tl, Eq.and.right(D2.quiet.one(tx), D2.quiet(tl), ev)))

def Laws.claims_self(_spec):
  {==}

def Laws.claims_member(_spec, _hd, _tl):
  {==}

# ---------------------------------------------------------------------------
# where a whole-workspace command runs

def Laws.hop_alone(_top):
  {==}

def Laws.hop_at_root(_top, _root):
  {==}

def Laws.hop_member(_top, _root, _hd, _tl):
  {==}

def Laws.hop_broken(_top, _why):
  {==}

def Laws.hop_keeps_words(_dir, _pwd, _prog, _words):
  {==}

def Laws.lib_keeps_env(_top, _root, _rel, _ch, _tt):
  {==}

def Laws.lib_keeps_env_alone(_top, _env):
  {==}

def Laws.lib_broken(_top, _why, _env):
  {==}

def Laws.lib_member(_top, _root, _hd, _tl):
  {==}

def Laws.lib_own(_top, _root):
  {==}

def Laws.lib_alone(_top):
  {==}

def Laws.lib_keeps_words(_lib, _pwd, _prog, _words):
  {==}

def Laws.lock_member(_top, _root, _hd, _tl):
  {==}

def Laws.lock_own(_top, _root):
  {==}
