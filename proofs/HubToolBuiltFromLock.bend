# proofs of laws/HubToolBuiltFromLock.bend
import Base
import ../src/check/eq.bend as Eq
import ../src/check/str.bend as Str
import ../src/toml/toml.bend as T
import ../src/ledger/manifest.bend as M
import ../src/lock/lock.bend as L
import ../src/lock/up.bend as Up
import ../src/lock/plan.bend as P
import ../src/ez/target.bend as Tgt
import ../src/tool/world.bend as TW
import ../src/tool/plan.bend as TP
import ../laws/HubToolBuiltFromLock.bend as Laws

def Laws.hub_pin_src(w, m, ss, nv, led, named, lock, pinned, hub):
  +pin = TP.pin.in(ss, TW.target(w))
  +over = TP.over.of(M.tool.bin(pin), M.tool.entry(pin))
  +goal : TP.Src = TP.HubPin{TW.target(w), nv, TP.hub.hash(ss, nv), over, TP.hub.slug(L.lock.hub(ss), nv)}
  %Equal.sym(M.Read, TW.project(w), M.Good{m}, led) : {TP.src.read(_, w) == goal : TP.Src}
  %Equal.sym(Bool, TP.unpinned(m, TW.target(w)), False{}, named) : {TP.src.pick(_, w) == goal : TP.Src}
  %Equal.sym(Maybe<&2, List<&2, T.Sect>>, TW.lock(w), Some{ss}, lock) : {TP.pinned(_, TW.target(w)) == goal : TP.Src}
  %Equal.sym(Bool, String.is_empty(M.tool.name(pin)), False{}, pinned)
    : {TP.pin.go(_, pin, ss, TW.target(w)) == goal : TP.Src}
  %Equal.sym(M.Source, M.tool.source(pin), M.Hub{nv}, hub)
    : {TP.pin.src(_, ss, TW.target(w), over) == goal : TP.Src}
  {==}

def Laws.hub_pin_rev(w, n, nv, h, o, s, src):
  %Equal.sym(TP.Src, TP.src(w), TP.HubPin{n, nv, h, o, s}, src) : {TP.rev.of(_, w) == h : String}
  {==}

def Laws.hub_pin_place(w, n, nv, h, o, s, src):
  %Equal.sym(TP.Src, TP.src(w), TP.HubPin{n, nv, h, o, s}, src) : {TP.place.of(_) == Tgt.remote(nv, s) : Tgt.Place}
  {==}

def Laws.hub_pin_file(w, n, nv, h, o, s, src):
  Equal.cong(TP.Src, String, found => TP.over.src(found, TW.want(w)), TP.src(w), TP.HubPin{n, nv, h, o, s}, src)

def Laws.hub_pin_present(w, n, nv, h, o, s, src):
  %Equal.sym(TP.Src, TP.src(w), TP.HubPin{n, nv, h, o, s}, src)
    : {TP.present.of(_, w) == TP.hub.has(TP.lock.sects(w), h, Tgt.file.of(o, TW.want(w))) : Bool}
  {==}

# ---------------------------------------------------------------------------
# a name with no package

# LAW: a World whose target refuses is refused past a cache root
law gone_root:
  for m: Maybe<&2, String>
  for +w: TW.World
  for h: {TP.refuses.plan(TP.plan.v(TP.decide.src(TP.src(w), w), w)) == True{} : Bool}
  {TP.refuses.plan(TP.plan.v(TP.decide.root(m, w), w)) == True{} : Bool}

def gone_root(m, _w, h):
  match m:
    case None{}:
      {==}
    case Some{_r}:
      h

# LAW: and past a link directory
law gone_bin:
  for none: Bool
  for +w: TW.World
  for h: {TP.refuses.plan(TP.plan.v(TP.decide.src(TP.src(w), w), w)) == True{} : Bool}
  {TP.refuses.plan(TP.plan.v(TP.decide.bin(none, w), w)) == True{} : Bool}

def gone_bin(none, w, h):
  match none:
    case True{}:
      {==}
    case False{}:
      gone_root(TW.cache.of(w), w, h)

def Laws.hub_pin_unresolved_refused(w, n, nv, h, o, s, src, gone):
  gone_bin(Bool.and(TP.links.act(TW.act(w)), TP.none(TW.bin.of(TW.env(w)))), w,
    (%Equal.sym(TP.Src, TP.src(w), TP.HubPin{n, nv, h, o, s}, src)
      : {TP.refuses.plan(TP.plan.v(TP.decide.src(_, w), w)) == True{} : Bool}
    %Equal.sym(Bool, TP.hub.whole(TP.lock.sects(w), nv, h), False{}, gone)
      : {TP.refuses.plan(TP.plan.v(TP.decide.hub(_, n, nv, w), w)) == True{} : Bool}
    {==}))

# ---------------------------------------------------------------------------
# git is asked nothing
#
# Only the checkout and a free remote's HEAD are asked of git. A hub pin has
# no HEAD to ask for, and its checkout is laid from the lock.

# what a checkout still has to ask git
def co.asks(checkout: TP.Co) -> List<&2, Up.Ask>:
  match checkout:
    case TP.Kept{_t, _l}:
      []
    case TP.Laid{_fs}:
      []
    case TP.CoWait{_asks, ups}:
      ups
    case TP.CoNo{_why}:
      []

# LAW: a hub pin's checkout, read or made, asks nothing
law quiet_fresh:
  for fresh: Bool
  for +w: TW.World
  for +n: String
  for +nv: String
  for +h: String
  for +o: String
  for +s: String
  for +src: {TP.src(w) == TP.HubPin{n, nv, h, o, s} : TP.Src}
  {co.asks(TP.co.fresh(fresh, nv, w)) == [] : List<&2, Up.Ask>}

def quiet_fresh(fresh, w, n, nv, h, o, s, src):
  match fresh:
    case True{}:
      {==}
    case False{}:
      %Equal.sym(TP.Src, TP.src(w), TP.HubPin{n, nv, h, o, s}, src)
        : {co.asks(TP.co.new(_, nv, w)) == [] : List<&2, Up.Ask>}
      {==}

law quiet_remote:
  for open: List<&2, TW.Ask>
  for +w: TW.World
  for +n: String
  for +nv: String
  for +h: String
  for +o: String
  for +s: String
  for +src: {TP.src(w) == TP.HubPin{n, nv, h, o, s} : TP.Src}
  {co.asks(TP.co.remote(open, nv, w)) == [] : List<&2, Up.Ask>}

def quiet_remote(open, w, n, nv, h, o, s, src):
  match open:
    case []:
      quiet_fresh(TP.fresh(w), w, n, nv, h, o, s, src)
    case _hd <> _tl:
      {==}

# LAW: whether its slug is a directory or not
law quiet_place:
  for ok: Bool
  for +w: TW.World
  for +n: String
  for +nv: String
  for +h: String
  for +o: String
  for +s: String
  for +src: {TP.src(w) == TP.HubPin{n, nv, h, o, s} : TP.Src}
  {co.asks(TP.co.of(Bool.pick(Tgt.Place, ok, Tgt.Remote{nv, s}, Tgt.Bad{"not a repository"}), w)) == []
    : List<&2, Up.Ask>}

def quiet_place(ok, w, n, nv, h, o, s, src):
  match ok:
    case True{}:
      quiet_remote(TP.opens(w, TP.reads(w)), w, n, nv, h, o, s, src)
    case False{}:
      {==}

law quiet_co:
  for +w: TW.World
  for +n: String
  for +nv: String
  for +h: String
  for +o: String
  for +s: String
  for +src: {TP.src(w) == TP.HubPin{n, nv, h, o, s} : TP.Src}
  {co.asks(TP.co(w)) == [] : List<&2, Up.Ask>}

def quiet_co(w, n, nv, h, o, s, src):
  %Equal.sym(Tgt.Place, TP.place(w), Tgt.remote(nv, s), Laws.hub_pin_place(w, n, nv, h, o, s, src))
    : {co.asks(TP.co.of(_, w)) == [] : List<&2, Up.Ask>}
  quiet_place(Tgt.slug.ok(s), w, n, nv, h, o, s, src)

# LAW: from the binary's record on, git is asked nothing whatever the target
law still_lock:
  for missing: Bool
  for +w: TW.World
  {Laws.git.asks(TP.decide.lock(missing, w)) == [] : List<&2, Up.Ask>}

def still_lock(missing, _w):
  match missing:
    case True{}:
      {==}
    case False{}:
      {==}

law still_cache:
  for open: List<&2, TW.Ask>
  for +w: TW.World
  {Laws.git.asks(TP.decide.cache(open, w)) == [] : List<&2, Up.Ask>}

def still_cache(open, w):
  match open:
    case []:
      still_lock(TP.unlocked(w), w)
    case _hd <> _tl:
      {==}

law still_present:
  for ok: Bool
  for +w: TW.World
  {Laws.git.asks(TP.decide.present(ok, w)) == [] : List<&2, Up.Ask>}

def still_present(ok, w):
  match ok:
    case True{}:
      still_cache(TP.cache.asks(w), w)
    case False{}:
      {==}

law still_file:
  for open: List<&2, TW.Ask>
  for +w: TW.World
  {Laws.git.asks(TP.decide.file(open, w)) == [] : List<&2, Up.Ask>}

def still_file(open, w):
  match open:
    case []:
      still_present(TP.present(w), w)
    case _hd <> _tl:
      {==}

law still_name:
  for ok: Bool
  for +w: TW.World
  {Laws.git.asks(TP.decide.name(ok, w)) == [] : List<&2, Up.Ask>}

def still_name(ok, w):
  match ok:
    case True{}:
      still_file(TP.file.asks(w), w)
    case False{}:
      {==}

law still_led:
  for led: M.Read
  for +w: TW.World
  {Laws.git.asks(TP.decide.led(led, w)) == [] : List<&2, Up.Ask>}

def still_led(led, w):
  match led:
    case M.Bad{_why}:
      {==}
    case M.Good{_m}:
      still_name(TP.name.ok(TP.name.raw(w)), w)

# LAW: so a checkout that asks nothing leaves nothing asked
law still_co:
  for checkout: TP.Co
  for +w: TW.World
  for quiet: {co.asks(checkout) == [] : List<&2, Up.Ask>}
  {Laws.git.asks(TP.decide.co(checkout, w)) == [] : List<&2, Up.Ask>}

def still_co(checkout, w, quiet):
  match checkout:
    case TP.Kept{_t, _l}:
      still_led(TP.led(w), w)
    case TP.Laid{_fs}:
      still_led(TP.led(w), w)
    case TP.CoWait{_asks, _ups}:
      quiet
    case TP.CoNo{_why}:
      {==}

# LAW: a hub pin goes from its slug to its checkout with no HEAD asked for
law still_slug:
  for ok: Bool
  for +url: String
  for +w: TW.World
  for +n: String
  for +nv: String
  for +h: String
  for +o: String
  for +s: String
  for +src: {TP.src(w) == TP.HubPin{n, nv, h, o, s} : TP.Src}
  {Laws.git.asks(TP.decide.slug(ok, url, w)) == [] : List<&2, Up.Ask>}

def still_slug(ok, url, w, n, nv, h, o, s, src):
  match ok:
    case True{}:
      %Equal.sym(TP.Src, TP.src(w), TP.HubPin{n, nv, h, o, s}, src)
        : {Laws.git.asks(TP.decide.head(_, url, w)) == [] : List<&2, Up.Ask>}
      still_co(TP.co(w), w, quiet_co(w, n, nv, h, o, s, src))
    case False{}:
      {==}

law still_place:
  for ok: Bool
  for +w: TW.World
  for +n: String
  for +nv: String
  for +h: String
  for +o: String
  for +s: String
  for +src: {TP.src(w) == TP.HubPin{n, nv, h, o, s} : TP.Src}
  {Laws.git.asks(TP.decide.place(Bool.pick(Tgt.Place, ok, Tgt.Remote{nv, s}, Tgt.Bad{"not a repository"}), w)) == []
    : List<&2, Up.Ask>}

def still_place(ok, w, n, nv, h, o, s, src):
  match ok:
    case True{}:
      still_slug(Tgt.slug.ok(s), nv, w, n, nv, h, o, s, src)
    case False{}:
      {==}

law still_hub:
  for ok: Bool
  for +w: TW.World
  for +n: String
  for +nv: String
  for +h: String
  for +o: String
  for +s: String
  for +src: {TP.src(w) == TP.HubPin{n, nv, h, o, s} : TP.Src}
  {Laws.git.asks(TP.decide.hub(ok, n, nv, w)) == [] : List<&2, Up.Ask>}

def still_hub(ok, w, n, nv, h, o, s, src):
  match ok:
    case True{}:
      %Equal.sym(Tgt.Place, TP.place(w), Tgt.remote(nv, s), Laws.hub_pin_place(w, n, nv, h, o, s, src))
        : {Laws.git.asks(TP.decide.place(_, w)) == [] : List<&2, Up.Ask>}
      still_place(Tgt.slug.ok(s), w, n, nv, h, o, s, src)
    case False{}:
      {==}

law still_root:
  for root: Maybe<&2, String>
  for +w: TW.World
  for +n: String
  for +nv: String
  for +h: String
  for +o: String
  for +s: String
  for +src: {TP.src(w) == TP.HubPin{n, nv, h, o, s} : TP.Src}
  {Laws.git.asks(TP.decide.root(root, w)) == [] : List<&2, Up.Ask>}

def still_root(root, w, n, nv, h, o, s, src):
  match root:
    case None{}:
      {==}
    case Some{_r}:
      %Equal.sym(TP.Src, TP.src(w), TP.HubPin{n, nv, h, o, s}, src)
        : {Laws.git.asks(TP.decide.src(_, w)) == [] : List<&2, Up.Ask>}
      still_hub(TP.hub.whole(TP.lock.sects(w), nv, h), w, n, nv, h, o, s, src)

law still_bin:
  for none: Bool
  for +w: TW.World
  for +n: String
  for +nv: String
  for +h: String
  for +o: String
  for +s: String
  for +src: {TP.src(w) == TP.HubPin{n, nv, h, o, s} : TP.Src}
  {Laws.git.asks(TP.decide.bin(none, w)) == [] : List<&2, Up.Ask>}

def still_bin(none, w, n, nv, h, o, s, src):
  match none:
    case True{}:
      {==}
    case False{}:
      still_root(TW.cache.of(w), w, n, nv, h, o, s, src)

def Laws.hub_pin_asks_no_git(w, n, nv, h, o, s, src):
  still_bin(Bool.and(TP.links.act(TW.act(w)), TP.none(TW.bin.of(TW.env(w)))), w, n, nv, h, o, s, src)

# ---------------------------------------------------------------------------
# the lock it is built with

def Laws.hub_lock_is_closure(ss, hs):
  match hs:
    case []:
      {==}
    case +h <> +t:
      Equal.cong(List<&2, String>, List<&2, String>, xs => h <> xs, P.packs.hashes(TP.hub.packs(ss, t)), t,
        Laws.hub_lock_is_closure(ss, t))

def Laws.hub_lock_is_served(ss, hs):
  match hs:
    case []:
      {==}
    case +h <> +t:
      Laws.hub_lock_is_served(ss, t)

def Laws.hub_lock_keeps_files(_ss, _hash, _hs):
  {==}

# LAW: the first name of a list, with whether its package is one of these and
# whether it is the name looked for decided
law keeps_step:
  for hit: Bool
  for kept: Bool
  for +nm: String
  for +hash: String
  for +t: List<&2, L.Name>
  for +hs: List<&2, String>
  for +nv: String
  for +ek: {L.seen.holds(hs, hash) == kept : Bool}
  for +eh: {String.eq(nm, nv) == hit : Bool}
  for held: {L.seen.holds(hs, L.name.at(hit, hash, _u => L.name.find(t, nv))) == True{} : Bool}
  for ih: {L.seen.holds(hs, L.name.find(t, nv)) == True{} : Bool}
    -> {L.name.find(TP.hub.names(t, hs), nv) == L.name.find(t, nv) : String}
  {L.name.find(TP.hub.name.put(kept, L.Name{nm, hash}, TP.hub.names(t, hs)), nv)
    == L.name.at(hit, hash, _u => L.name.find(t, nv)) : String}

def keeps_step(hit, kept, nm, hash, t, hs, nv, ek, eh, held, ih):
  match hit kept:
    case True{} True{}:
      %Equal.sym(Bool, String.eq(nm, nv), True{}, eh)
        : {L.name.at(_, hash, _u => L.name.find(TP.hub.names(t, hs), nv)) == hash : String}
      {==}
    case True{} False{}:
      Eq.bit.absurd2(&2, {L.name.find(TP.hub.names(t, hs), nv) == hash : String},
        Equal.trans(Bool, True{}, L.seen.holds(hs, hash), False{},
          Equal.sym(Bool, L.seen.holds(hs, hash), True{}, held), ek))
    case False{} True{}:
      %Equal.sym(Bool, String.eq(nm, nv), False{}, eh)
        : {L.name.at(_, hash, _u => L.name.find(TP.hub.names(t, hs), nv)) == L.name.find(t, nv) : String}
      ih(held)
    case False{} False{}:
      ih(held)

def Laws.hub_lock_keeps_names(ns, hs, nv, held):
  match ns:
    case []:
      {==}
    case L.Name{+nm, +hash} <> +t:
      keeps_step(String.eq(nm, nv), L.seen.holds(hs, hash), nm, hash, t, hs, nv, {==}, {==}, held,
        e => Laws.hub_lock_keeps_names(t, hs, nv, e))

# LAW: a name put among them only when its package is one keeps them so
law among_put:
  for kept: Bool
  for +nm: String
  for +hash: String
  for +rest: List<&2, L.Name>
  for +hs: List<&2, String>
  for ek: {L.seen.holds(hs, hash) == kept : Bool}
  for er: {Laws.among(rest, hs) == True{} : Bool}
  {Laws.among(TP.hub.name.put(kept, L.Name{nm, hash}, rest), hs) == True{} : Bool}

def among_put(kept, _nm, hash, rest, hs, ek, er):
  match kept:
    case True{}:
      Str.and_true(L.seen.holds(hs, hash), Laws.among(rest, hs), ek, er)
    case False{}:
      er

def Laws.hub_lock_names_closure(ns, hs):
  match ns:
    case []:
      {==}
    case L.Name{+nm, +hash} <> +t:
      among_put(L.seen.holds(hs, hash), nm, hash, TP.hub.names(t, hs), hs, {==}, Laws.hub_lock_names_closure(t, hs))
