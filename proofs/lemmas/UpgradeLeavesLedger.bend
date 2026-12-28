# what an upgrade that does not stop leaves: the ledger it read, when no pin
# moved, and otherwise one that can be written; and that none of its own
# files is ez.toml, which `Asks.next` puts among them, so that the ez.toml an
# upgrade writes is the asks of the ledger it leaves
import Base
import ../../src/check/eq.bend as Eq
import ../../src/ledger/manifest.bend as M
import ../../src/ledger/render.bend as Rend
import ../../src/ledger/ignore.bend as I
import ../../src/ledger/upgrade.bend as U
import ../../src/lock/book.bend as Book
import ../../src/lock/up.bend as Up
import ../../src/lock/plan.bend as P
import ../../src/lock/asks.bend as Asks
import ../../src/lock/world.bend as W
import ../../laws/PlainLockWritesOnlyLock.bend as L1
import ../../laws/defs/WorldAfterLock.bend as D1
import ./AllowlistBlock.bend as M1
import ./UpgradeWritesAroundLedger.bend as M2
import ./PlanEffectFacts.bend as M3

# whether a ledger was read and can be written
def fits(model: M.Read) -> Bool:
  match model:
    case M.Bad{_why}:
      False{}
    case M.Good{mm}:
      Rend.renderable(mm)

# the ledger it leaves, by whether a pin moved
def leaves.at(moved: Bool, stop: String, model: M.Read, read: M.Read) -> Type:
  match moved:
    case True{}:
      {String.is_empty(stop) == True{} : Bool} -> {fits(model) == True{} : Bool}
    case False{}:
      {model == read : M.Read}

# whether no file of a list is ez.toml
def toml.free(es: List<&2, Up.Edit>) -> Bool:
  match es:
    case []:
      True{}
    case Up.Edit{at, _text} <> tl:
      rest = toml.free(tl)
      Bool.and(Bool.not(String.eq(at, "ez.toml")), rest)

# what a decision leaves, over the ledger it read
def leaves(+nx: Up.Next, +read: M.Read) -> Type:
  leaves.at(Up.next.moved(nx), Up.next.stop(nx), Up.next.model(nx), read) &
    {toml.free(Up.next.edits(nx)) == True{} : Bool}

# LAW: files none of which is ez.toml leave the ledger as it was
law free_left:
  for es: List<&2, Up.Edit>
  for +ledger: Maybe<&2, Book.Book>
  for +free: {toml.free(es) == True{} : Bool}
  {D1.ledger.left(es, ledger) == ledger : Maybe<&2, Book.Book>}

def free_left(es, ledger, free):
  match es:
    case []:
      {==}
    case Up.Edit{+at, +text} <> +tl:
      %Equal.sym(Bool, String.eq(at, "ez.toml"), False{},
        Eq.not.true(String.eq(at, "ez.toml"), Eq.and.left(Bool.not(String.eq(at, "ez.toml")), toml.free(tl), free)))
        : {D1.ledger.pick(_, text, D1.ledger.left(tl, ledger)) == ledger : Maybe<&2, Book.Book>}
      free_left(tl, ledger, Eq.and.right(Bool.not(String.eq(at, "ez.toml")), toml.free(tl), free))

# LAW: and what is written there is what comes after them
law free_put:
  for es: List<&2, Up.Edit>
  for +rest: List<&2, P.Effect>
  for +free: {toml.free(es) == True{} : Bool}
  {P.put.in(P.edits.of(es, rest), "ez.toml") == P.put.in(rest, "ez.toml") : P.Wrote}

def free_put(es, rest, free):
  match es:
    case []:
      {==}
    case Up.Edit{+at, +text} <> +tl:
      Equal.trans(P.Wrote, P.put.one(P.Write{at, text}, "ez.toml", P.put.in(P.edits.of(tl, rest), "ez.toml")),
        P.put.in(P.edits.of(tl, rest), "ez.toml"), P.put.in(rest, "ez.toml"),
        M1.put_one_other(at, text, "ez.toml", P.put.in(P.edits.of(tl, rest), "ez.toml"),
          Eq.not.true(String.eq(at, "ez.toml"),
            Eq.and.left(Bool.not(String.eq(at, "ez.toml")), toml.free(tl), free))),
        free_put(tl, rest, Eq.and.right(Bool.not(String.eq(at, "ez.toml")), toml.free(tl), free)))

# LAW: a ledger the upgrade does not stop over can be written
law fit_said:
  for fit: Bool
  for left: String
  for no: {String.is_empty(Bool.pick(String, fit, left, Rend.unrenderable())) == True{} : Bool}
  {fit == True{} : Bool}

def fit_said(fit, _left, no):
  match fit:
    case True{}:
      {==}
    case False{}:
      Eq.bit.absurd(&2, {False{} == True{} : Bool}, no)

# LAW: the one file it writes of its own is not ez.toml
law ignore_free:
  for same: Bool
  for +text: String
  {toml.free(Up.edit.if(same, ".gitignore", text, [])) == True{} : Bool}

def ignore_free(same, _text):
  match same:
    case True{}:
      {==}
    case False{}:
      {==}

# LAW: with every answer in, by whether a pin moved
law done_leaves.at:
  for moved: Bool
  for +next: M.Manifest
  for old: M.Manifest
  for +left: String
  leaves.at(moved, Up.fit.why(moved, next, left), Up.model.next(moved, next, old), M.Good{old})

def done_leaves.at(moved, next, _old, left):
  match moved:
    case True{}:
      no => fit_said(Rend.renderable(next), left, no)
    case False{}:
      {==}

# LAW: with every answer in
law done_leaves:
  for old: M.Manifest
  for dd: Up.Deps
  for tt: Up.Tools
  for +ignore: String
  for fs: List<&2, Up.Found>
  leaves(Up.done(old, dd, tt, ignore, fs), M.Good{old})

def done_leaves(old, dd, tt, ignore, _fs):
  match old dd tt:
    case M.Manifest{+name, +entry, +bin, +hub, +pa, +pv, +ods, +ots} Up.Deps{+ds, _ss, es, dm, _dsy, _dtr, _da, _db}
      Up.Tools{+ts, tm, _tsy, _ta, _tb}:
      (done_leaves.at(Bool.or(dm, tm), M.Manifest{name, entry, bin, hub, pa, pv, ds, ts},
          M.Manifest{name, entry, bin, hub, pa, pv, ods, ots}, Up.stranded(ds, es)),
        ignore_free(String.eq(I.sync(ds, ignore), ignore), I.sync(ds, ignore)))

# LAW: once the sources are asked for
law srcs_leaves:
  for srcs: Up.Srcs
  for +old: M.Manifest
  for dd: Up.Deps
  for tt: Up.Tools
  for +ignore: String
  leaves(Up.got.srcs(srcs, old, dd, tt, ignore), M.Good{old})

def srcs_leaves(srcs, old, dd, tt, ignore):
  match srcs:
    case Up.Srcs{fs}:
      done_leaves(old, dd, tt, ignore, fs)
    case Up.SrcsWait{_ask}:
      ({==}, {==})
    case Up.SrcsNo{_why}:
      ({==}, {==})

# LAW: once `.gitignore` is
law ignore_leaves:
  for said: Up.Said
  for +srcs: Up.Srcs
  for +old: M.Manifest
  for dd: Up.Deps
  for tt: Up.Tools
  leaves(Up.got.ignore(said, srcs, old, dd, tt), M.Good{old})

def ignore_leaves(said, srcs, old, dd, tt):
  match said:
    case Up.Said{+ignore}:
      srcs_leaves(srcs, old, dd, tt, ignore)
    case Up.Unsaid{_why}:
      ({==}, {==})
    case Up.Unasked{_ask}:
      ({==}, {==})

# LAW: once every pin is answered, or still asks
law asks_leaves:
  for asks: List<&2, Up.Ask>
  for +rs: List<&2, Up.Reply>
  for +old: M.Manifest
  for +dd: Up.Deps
  for tt: Up.Tools
  leaves(Up.pins.asks(asks, rs, old, dd, tt), M.Good{old})

def asks_leaves(asks, rs, old, dd, tt):
  match asks:
    case []:
      ignore_leaves(Up.text.said(rs, Up.Ignore{}), Up.ask.srcs(List.is_empty(&2, U.Swap, Up.deps.edits(dd)), rs), old,
        dd, tt)
    case _hd <> _tl:
      ({==}, {==})

# LAW: whether or not a pin refused
law bad_leaves:
  for clean: Bool
  for +bad: String
  for asks: List<&2, Up.Ask>
  for +rs: List<&2, Up.Reply>
  for +old: M.Manifest
  for +dd: Up.Deps
  for tt: Up.Tools
  leaves(Up.pins.bad(clean, bad, asks, rs, old, dd, tt), M.Good{old})

def bad_leaves(clean, _bad, asks, rs, old, dd, tt):
  match clean:
    case True{}:
      asks_leaves(asks, rs, old, dd, tt)
    case False{}:
      ({==}, {==})

# LAW: the pins' answers together
law pins_leaves:
  for dd: Up.Deps
  for tt: Up.Tools
  for +rs: List<&2, Up.Reply>
  for +old: M.Manifest
  leaves(Up.pins(dd, tt, rs, old), M.Good{old})

def pins_leaves(dd, tt, rs, old):
  match dd tt:
    case Up.Deps{ds, ss, es, dm, dsy, dtr, dasks, +dbad} Up.Tools{ts, tm, tsy, tasks, +tbad}:
      bad_leaves(Bool.and(String.is_empty(dbad), String.is_empty(tbad)),
        Bool.pick(String, String.is_empty(dbad), tbad, dbad), List.append(&2, Up.Ask, dasks, tasks), rs, old,
        Up.Deps{ds, ss, es, dm, dsy, dtr, [], ""}, Up.Tools{ts, tm, tsy, [], ""})

# LAW: whether or not `--package` names something
law known_leaves:
  for ok: Bool
  for +only: String
  for +rs: List<&2, Up.Reply>
  for old: M.Manifest
  leaves(Up.known(ok, only, rs, old), M.Good{old})

def known_leaves(ok, only, rs, old):
  match ok:
    case False{}:
      ({==}, {==})
    case True{}:
      match old:
        case M.Manifest{+name, +entry, +bin, +hub, +pa, +pv, +ds, +ts}:
          pins_leaves(Up.deps.walk(rs, only, M.hub.or(hub), ds), Up.tools.walk(rs, only, M.hub.or(hub), ts), rs,
            M.Manifest{name, entry, bin, hub, pa, pv, ds, ts})

# LAW: so every decision an upgrade makes is one
law next_leaves:
  for +only: String
  for read: M.Read
  for +rs: List<&2, Up.Reply>
  leaves(Up.next(only, read, rs), read)

def next_leaves(only, read, rs):
  match read:
    case M.Bad{_why}:
      ({==}, {==})
    case M.Good{mm}:
      match mm:
        case M.Manifest{+name, +entry, +bin, +hub, +pa, +pv, +ds, +ts}:
          known_leaves(Bool.or(U.known(only, ds), M.tool.known(only, ts)), only, rs,
            M.Manifest{name, entry, bin, hub, pa, pv, ds, ts})

# ---------------------------------------------------------------------------
# the ez.toml an upgrade writes

# LAW: a ledger left when a pin moved can be written
law moved_fits:
  for moved: Bool
  for +stop: String
  for +model: M.Read
  for +read: M.Read
  for at: leaves.at(moved, stop, model, read)
  for em: {moved == True{} : Bool}
  for no: {String.is_empty(stop) == True{} : Bool}
  {fits(model) == True{} : Bool}

def moved_fits(moved, _stop, model, _read, at, em, no):
  match moved:
    case True{}:
      at(no)
    case False{}:
      Eq.bit.absurd(&2, {fits(model) == True{} : Bool}, em)

# what a path was written with, "" when it was left as it was
def wrote.text(wrote: P.Wrote) -> String:
  match wrote:
    case P.Kept{}:
      ""
    case P.Put{text}:
      text

# whether a path was written
def wrote.is(wrote: P.Wrote) -> Bool:
  match wrote:
    case P.Kept{}:
      False{}
    case P.Put{_text}:
      True{}

# LAW: ez.toml written, when nothing else writes it, is written because a pin
# moved, with the text put there
law wrote_toml:
  for moved: Bool
  for +shown: String
  for +es: List<&2, Up.Edit>
  for +rest: List<&2, P.Effect>
  for +text: String
  for quiet: {P.put.in(P.edits.of(es, rest), "ez.toml") == P.Kept{} : P.Wrote}
  for put: {P.put.in(P.edits.of(Asks.edit.toml(moved, _u => shown, es), rest), "ez.toml") == P.Put{text} : P.Wrote}
  {moved == True{} : Bool} & {text == shown : String}

def wrote_toml(moved, shown, es, rest, text, quiet, put):
  match moved:
    case True{}:
      +left = P.put.in(P.edits.of(es, rest), "ez.toml")
      ({==}, Equal.sym(String, shown, text, Equal.cong(P.Wrote, String, x => wrote.text(x), P.Put{shown}, P.Put{text},
        Equal.trans(P.Wrote, P.Put{shown}, P.put.one(P.Write{"ez.toml", shown}, "ez.toml", left), P.Put{text},
          Equal.cong(P.Wrote, P.Wrote, x => P.put.one(P.Write{"ez.toml", shown}, "ez.toml", x), P.Kept{}, left,
            Equal.sym(P.Wrote, left, P.Kept{}, quiet)),
          put))))
    case False{}:
      +left = P.put.in(P.edits.of(es, rest), "ez.toml")
      Eq.bit.absurd(&1, {False{} == True{} : Bool} & {text == shown : String},
        Equal.cong(P.Wrote, Bool, x => wrote.is(x), P.Kept{}, P.Put{text},
          Equal.trans(P.Wrote, P.Kept{}, left, P.Put{text}, Equal.sym(P.Wrote, left, P.Kept{}, quiet), put)))

# LAW: what an upgrade writes after its own files is not ez.toml, when no
# source it read is there
law rest_kept:
  for +fs: List<&2, Up.Found>
  for +sw: List<&2, U.Swap>
  for +ds: List<&2, String>
  for +lt: String
  for +miss: {D1.found.miss(fs, "ez.toml") == True{} : Bool}
  {P.put.in(P.edits.of(Up.edit.sources(fs, sw), P.drops.of(ds, [P.Write{P.lockfile(), lt}])), "ez.toml")
    == P.Kept{} : P.Wrote}

def rest_kept(fs, sw, ds, lt, miss):
  +tail = P.drops.of(ds, [P.Write{P.lockfile(), lt}])
  Equal.trans(P.Wrote, P.put.in(P.edits.of(Up.edit.sources(fs, sw), tail), "ez.toml"), P.put.in(tail, "ez.toml"),
    P.Kept{}, M2.src_miss(fs, sw, tail, "ez.toml", miss), M3.drops_put(ds, [P.Write{P.lockfile(), lt}], "ez.toml"))

# LAW: so with the plan an upgrade makes, whatever its lock is
law plan_wrote:
  for doc: P.Doc
  for +nx: Up.Next
  for +ledger: Maybe<&2, Book.Book>
  for +cs: List<&2, String>
  for +js: List<&2, W.Judged>
  for +text: String
  for +free: {toml.free(Up.next.edits(nx)) == True{} : Bool}
  for put: {P.put.plan(P.made(Asks.next(ledger, nx), cs, js, doc), "ez.toml") == P.Put{text} : P.Wrote}
  for miss: {D1.found.miss(Up.next.found(nx), "ez.toml") == True{} : Bool}
  {Up.next.moved(nx) == True{} : Bool} & {text == Asks.text.read(Asks.written(ledger), Up.next.model(nx)) : String}

def plan_wrote(doc, nx, ledger, cs, js, text, free, put, miss):
  match doc:
    case P.Stop{_why}:
      Eq.bit.absurd(&1, {Up.next.moved(nx) == True{} : Bool} & {text == Asks.text.read(Asks.written(ledger),
        Up.next.model(nx)) : String}, Equal.cong(P.Wrote, Bool, x => wrote.is(x), P.Kept{}, P.Put{text}, put))
    case P.Doc{+lt}:
      +out = Asks.next(ledger, nx)
      +rest = P.edits.of(Up.edit.sources(Up.next.found(nx), Up.next.swaps(nx)),
        P.drops.of(Up.next.drops(nx), [P.Write{P.lockfile(), lt}]))
      wrote_toml(Up.next.moved(nx), Asks.text.read(Asks.written(ledger), Up.next.model(nx)), Up.next.edits(nx), rest,
        text,
        Equal.trans(P.Wrote, P.put.in(P.edits.of(Up.next.edits(nx), rest), "ez.toml"), P.put.in(rest, "ez.toml"),
          P.Kept{}, free_put(Up.next.edits(nx), rest, free),
          rest_kept(Up.next.found(nx), Up.next.swaps(nx), Up.next.drops(nx), lt, miss)),
        Equal.trans(P.Wrote, P.put.in(P.edits.of(Up.next.edits(out), rest), "ez.toml"),
          P.put.plan(P.made(out, cs, js, P.Doc{lt}), "ez.toml"), P.Put{text},
          Equal.sym(P.Wrote, P.put.plan(P.made(out, cs, js, P.Doc{lt}), "ez.toml"),
            P.put.in(P.edits.of(Up.next.edits(out), rest), "ez.toml"), M3.made_edits(out, cs, js, lt, "ez.toml")),
          put))

# LAW: and with what the decision leaves whole
law leaves_wrote:
  for doc: P.Doc
  for +nx: Up.Next
  for +ledger: Maybe<&2, Book.Book>
  for +cs: List<&2, String>
  for +js: List<&2, W.Judged>
  for +text: String
  for hl: leaves(nx, W.parsed(ledger))
  for put: {P.put.plan(P.made(Asks.next(ledger, nx), cs, js, doc), "ez.toml") == P.Put{text} : P.Wrote}
  for miss: {D1.found.miss(Up.next.found(nx), "ez.toml") == True{} : Bool}
  {Up.next.moved(nx) == True{} : Bool} & {text == Asks.text.read(Asks.written(ledger), Up.next.model(nx)) : String}

def leaves_wrote(doc, nx, ledger, cs, js, text, hl, put, miss):
  (_at, free) = hl
  plan_wrote(doc, nx, ledger, cs, js, text, free, put, miss)

# LAW: a plain lock writes no ez.toml, so a lock that wrote it is an upgrade
law plain_wrote:
  for +only: String
  for +here: String
  for +ledger: Maybe<&2, Book.Book>
  for +listing: W.Listing
  for +replies: List<&2, W.Reply>
  for +ups: List<&2, Up.Reply>
  for +text: String
  for put: {P.put(W.World{W.Args{False{}, only, here}, ledger, listing, replies, ups}, "ez.toml") == P.Put{text}
    : P.Wrote}
  {False{} == True{} : Bool}

def plain_wrote(only, here, ledger, listing, replies, ups, text, put):
  +ww : W.World = W.World{W.Args{False{}, only, here}, ledger, listing, replies, ups}
  Equal.cong(P.Wrote, Bool, x => wrote.is(x), P.Kept{}, P.Put{text},
    Equal.trans(P.Wrote, P.Kept{}, P.put(ww, "ez.toml"), P.Put{text},
      Equal.sym(P.Wrote, P.put(ww, "ez.toml"), P.Kept{}, L1.plain_lock_writes_only_lock(ww, {==}, "ez.toml", {==})),
      put))
