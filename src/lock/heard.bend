# answers with what the planner makes of them, worked out once. A hub package
# read from its tree under BEND_LIB is checked when it arrives, since its
# bytes decide whether the hub has to be asked, and the lock needs that same
# verdict to decide, and in every round the package's imports. The lock being
# rewritten is parsed for the packages it records, and the planner reads names
# out of the same text. Each is kept beside the answer with the proof that it
# is the answer's own, so a wrong one cannot be written down.
import Base
import ../ledger/manifest.bend as M
import ../toml/toml.bend as T
import ./book.bend as Book
import ./lock.bend as L
import ./plan.bend as P
import ./up.bend as Up
import ./world.bend as W

# the lock being rewritten, with its tables
type Held is Data:
  Held{text: String, tables: List<&2, T.Sect>, parsed: {T.sects(T.parse(text)) == tables : List<&2, T.Sect>}}

# a lock's text, parsed
def hold(+text: String) -> Held:
  Held{text, T.sects(T.parse(text)), {==}}

# the dependencies its tables record
def held.deps(held: Held) -> List<&2, M.Dep>:
  Held{_text, tables, _parsed} = held
  M.deps(tables)

# one question's answer. `Lock` is the lock being rewritten, with the names it
# records. `Read` is a package, `texts` its texts that import a package.
# `Tree` is one whose bytes were checked, too, and `verdict` is what the check
# said.
type Heard is Data:
  Plain{reply: W.Reply}
  Lock{ask: W.Ask, text: String, names: List<&2, L.Name>, read: {L.names.read(text) == names : List<&2, L.Name>}}
  Read{ask: W.Ask, how: W.How, manifest: String, ss: List<&2, String>, texts: List<&2, String>,
    sifted: {P.importers(ss) == texts : List<&2, String>}}
  Tree{ask: W.Ask, how: W.How, manifest: String, ss: List<&2, String>, verdict: W.Verdict,
    texts: List<&2, String>, checked: {W.body(W.ask.hash(ask), manifest, ss) == verdict : W.Verdict},
    sifted: {P.importers(ss) == texts : List<&2, String>}}

# an answer, with a package's texts sifted
def of.answer(answer: W.Answer, +ask: W.Ask) -> Heard:
  match answer:
    case W.Got{how, manifest, +ss}:
      Read{ask, how, manifest, ss, P.importers(ss), {==}}
    case W.Miss{why}:
      Plain{W.Reply{ask, W.Miss{why}}}
    case W.Said{text}:
      Plain{W.Reply{ask, W.Said{text}}}
    case W.Locked{text}:
      Plain{W.Reply{ask, W.Locked{text}}}

# an answer to a question, so
def of(rp: W.Reply) -> Heard:
  W.Reply{ask, answer} = rp
  of.answer(answer, ask)

# a package's answer, checked
def tree(+ask: W.Ask, how: W.How, +manifest: String, +ss: List<&2, String>) -> Heard:
  Tree{ask, how, manifest, ss, W.body(W.ask.hash(ask), manifest, ss), P.importers(ss), {==}, {==}}

# the lock being rewritten, as the answer to a question
def lock(+ask: W.Ask, held: Held) -> Heard:
  Held{+text, +tables, parsed} = held
  Lock{ask, text, L.names.valid(L.names(tables)), Equal.cong(List<&2, T.Sect>, List<&2, L.Name>,
    ts => L.names.valid(L.names(ts)), T.sects(T.parse(text)), tables, parsed)}

# the answer alone
def reply(heard: Heard) -> W.Reply:
  match heard:
    case Plain{rp}:
      rp
    case Lock{ask, text, _names, _read}:
      W.Reply{ask, W.Locked{text}}
    case Read{ask, how, manifest, ss, _texts, _sifted}:
      W.Reply{ask, W.Got{how, manifest, ss}}
    case Tree{ask, how, manifest, ss, _verdict, _texts, _checked, _sifted}:
      W.Reply{ask, W.Got{how, manifest, ss}}

# the answers alone, in their order
def replies(hs: List<&2, Heard>) -> List<&2, W.Reply>:
  match hs:
    case []:
      []
    case h <> t:
      reply(h) <> replies(t)

# answers as they come
def all(rs: List<&2, W.Reply>) -> List<&2, Heard>:
  match rs:
    case []:
      []
    case h <> t:
      of(h) <> all(t)

# a checked tree, when the check passed
def laid.passed(verdict: W.Verdict, heard: Heard) -> Maybe<&2, Heard>:
  match verdict:
    case W.Ok{_fs, _ss}:
      Some{heard}
    case W.No{_why}:
      None{}
    case W.Named{_names}:
      None{}

def laid.checked(heard: Heard) -> Maybe<&2, Heard>:
  match heard:
    case Plain{_reply}:
      None{}
    case Lock{_ask, _text, _names, _read}:
      None{}
    case Read{_ask, _how, _manifest, _ss, _texts, _sifted}:
      None{}
    case Tree{ask, how, manifest, ss, +verdict, texts, checked, sifted}:
      laid.passed(verdict, Tree{ask, how, manifest, ss, verdict, texts, checked, sifted})

def laid.recorded(known: Bool, +ask: W.Ask, +manifest: String, +ss: List<&2, String>) -> Maybe<&2, Heard>:
  match known:
    case True{}:
      laid.checked(tree(ask, W.Served{True{}}, manifest, ss))
    case False{}:
      None{}

# `W.laid.hub` over the tables of the lock being rewritten: the answer the
# tree under BEND_LIB gives to a question about a hub package, or None when
# the hub has to be asked
def laid(held: Held, +hub: String, +ask: W.Ask, +manifest: String, +ss: List<&2, String>) -> Maybe<&2, Heard>:
  Held{_text, tables, _parsed} = held
  laid.recorded(L.records.hub(tables, hub, W.ask.hash(ask)), ask, manifest, ss)

# ---------------------------------------------------------------------------
# what the planner makes of them

# an answer as a round reads it (`P.scan`, `P.lean`)
def scan.one(heard: Heard) -> W.Judged:
  match heard:
    case Plain{rp}:
      W.Reply{+ask, answer} = rp
      W.Judged{W.ask.hash(ask), P.lean.verdict(P.scan.one(W.ask.hash(ask), P.ask.hub(ask), answer))}
    case Lock{ask, _text, names, _read}:
      W.Judged{W.ask.hash(ask), W.Named{names}}
    case Read{ask, _how, _manifest, _ss, texts, _sifted}:
      W.Judged{W.ask.hash(ask), W.Ok{[], texts}}
    case Tree{ask, _how, _manifest, _ss, _verdict, texts, _checked, _sifted}:
      W.Judged{W.ask.hash(ask), W.Ok{[], texts}}

# every answer, so
def scan(hs: List<&2, Heard>) -> List<&2, W.Judged>:
  match hs:
    case []:
      []
    case h <> t:
      scan.one(h) <> scan(t)

# a checked tree against where the ledger says its package comes from. Only
# the hub's answer is the check alone.
def accept.tree(
  src: L.Src,
  how: W.How,
  verdict: W.Verdict,
  +hash: String,
  +manifest: String,
  +ss: List<&2, String>
) -> W.Verdict:
  match src:
    case L.Hub{}:
      match how:
        case W.Served{_held}:
          verdict
        case W.Lib{}:
          W.accept.src(L.Hub{}, W.Lib{}, hash, manifest, ss)
        case W.Clone{got}:
          W.accept.src(L.Hub{}, W.Clone{got}, hash, manifest, ss)
    case L.Git{url, rev, entry, root, nar, tag}:
      W.accept.src(L.Git{url, rev, entry, root, nar, tag}, how, hash, manifest, ss)
    case L.Member{path, entry}:
      W.accept.src(L.Member{path, entry}, how, hash, manifest, ss)

# the texts of a checked tree that import a package, when the check alone is
# its verdict
def texts.known(src: L.Src, how: W.How, texts: List<&2, String>) -> Maybe<&2, List<&2, String>>:
  match src:
    case L.Hub{}:
      match how:
        case W.Served{_held}:
          Some{texts}
        case _:
          None{}
    case _:
      None{}

# a verdict with only the texts that import a package (`P.lean.verdict`),
# which may be known already
def lean.verdict(known: Maybe<&2, List<&2, String>>, verdict: W.Verdict) -> W.Verdict:
  match known:
    case None{}:
      P.lean.verdict(verdict)
    case Some{texts}:
      match verdict:
        case W.Ok{fs, _ss}:
          W.Ok{fs, texts}
        case W.No{why}:
          W.No{why}
        case W.Named{names}:
          W.Named{names}

# answers judged, and the same verdicts with only the texts that import a
# package
type Judged is Data:
  Judged{whole: List<&2, W.Judged>, lean: List<&2, W.Judged>}

# a verdict in front of the others
def judge.put(+hash: String, +verdict: W.Verdict, known: Maybe<&2, List<&2, String>>, rest: Judged) -> Judged:
  Judged{js, ls} = rest
  Judged{W.Judged{hash, verdict} <> js, W.Judged{hash, lean.verdict(known, verdict)} <> ls}

# an answer judged (`W.accept`), in front of the others
def judge.one(+orgs: List<&2, L.Origin>, +hub: String, heard: Heard, rest: Judged) -> Judged:
  match heard:
    case Plain{rp}:
      W.Reply{ask, answer} = rp
      +hash = W.ask.hash(ask)
      judge.put(hash, W.accept(orgs, hub, hash, answer), None{}, rest)
    case Lock{ask, _text, names, _read}:
      judge.put(W.ask.hash(ask), W.Named{names}, None{}, rest)
    case Read{ask, +how, manifest, ss, texts, _sifted}:
      +hash = W.ask.hash(ask)
      +src = L.origin(orgs, hash)
      judge.put(hash, W.accept.src(src, how, hash, manifest, ss), texts.known(src, how, texts), rest)
    case Tree{ask, +how, manifest, ss, verdict, texts, _checked, _sifted}:
      +hash = W.ask.hash(ask)
      +src = L.origin(orgs, hash)
      judge.put(hash, accept.tree(src, how, verdict, hash, manifest, ss), texts.known(src, how, texts), rest)

# every answer judged (`W.judge`)
def judge(+orgs: List<&2, L.Origin>, +hub: String, hs: List<&2, Heard>) -> Judged:
  match hs:
    case []:
      Judged{[], []}
    case h <> t:
      judge.one(orgs, hub, h, judge(orgs, hub, t))

# ---------------------------------------------------------------------------
# the step

# the names of a World's listing as it holds them: none, or the listing's own
def names.held(listing: W.Listing, names: Maybe<&2, P.Fronts>) -> Maybe<&2, P.Fronts>:
  match names:
    case None{}:
      None{}
    case Some{_fr}:
      Some{P.fronts(listing)}

# everything `ez lock` reads (`W.World`), its package answers with what was
# worked out, and what the committed sources name, when that is read once
type World is Data:
  World{
    args: W.Args,
    ledger: Maybe<&2, Book.Book>,
    listing: W.Listing,
    names: Maybe<&2, P.Fronts>,
    read: {names.held(listing, names) == names : Maybe<&2, P.Fronts>},
    heard: List<&2, Heard>,
    ups: List<&2, Up.Reply>}

# a World whose sources' names are read when they are asked for
def world.bare(
  args: W.Args,
  ledger: Maybe<&2, Book.Book>,
  listing: W.Listing,
  heard: List<&2, Heard>,
  ups: List<&2, Up.Reply>
) -> World:
  World{args, ledger, listing, None{}, {==}, heard, ups}

# the names a World holds: a plain lock's, read once. An upgrade rewrites
# import lines, and reads them when it plans.
def names.of(up: Bool, +listing: W.Listing) -> Maybe<&2, P.Fronts>:
  match up:
    case True{}:
      None{}
    case False{}:
      Some{P.fronts(listing)}

# whether a command upgrades
def args.up(args: W.Args) -> Bool:
  W.Args{up, _only, _here} = args
  up

# and they are the listing's
law names.own:
  for up: Bool
  for +listing: W.Listing
  {names.held(listing, names.of(up, listing)) == names.of(up, listing) : Maybe<&2, P.Fronts>}

def names.own(up, listing):
  match up:
    case True{}:
      {==}
    case False{}:
      {==}

# the World alone
def world(hw: World) -> W.World:
  World{args, ledger, listing, _names, _read, hs, ups} = hw
  W.World{args, ledger, listing, replies(hs), ups}

# a World, its answers as they come
def start(world: W.World) -> World:
  W.World{+args, ledger, +listing, rs, ups} = world
  +up = args.up(args)
  World{args, ledger, listing, names.of(up, listing), names.own(up, listing), all(rs), ups}

# the World with more answers in it
def more(hw: World, more: List<&2, Heard>, us: List<&2, Up.Reply>) -> World:
  World{args, ledger, listing, names, read, hs, ups} = hw
  World{args, ledger, listing, names, read, List.append(&2, Heard, hs, more), List.append(&2, Up.Reply, ups, us)}

# the answers to the upgrade's own trees, which come before the others
def trees(+nx: Up.Next) -> List<&2, W.Reply>:
  W.laid.replies(Up.next.trees(nx), W.next.origins(nx), W.next.hub(nx))

# what a round still asks (`P.open.of`)
def open.with(
  +held: Maybe<&2, P.Fronts>,
  +here: String,
  +nx: Up.Next,
  +listing: W.Listing,
  hs: List<&2, Heard>
) -> P.Open:
  +moved = W.listing.of(nx, listing)
  P.open.stop.with(P.fronts.or(held, moved), String.is_empty(Up.next.stop(nx)), here, Up.next.model(nx), moved,
    List.append(&2, W.Judged, P.lean(P.scan(trees(nx))), scan(hs)))

# and with the names read here
def open(+here: String, +nx: Up.Next, +listing: W.Listing, hs: List<&2, Heard>) -> P.Open:
  open.with(None{}, here, nx, listing, hs)

# the lock decided over the answers judged, the upgrade's own trees' in front
def doc.judged.with(
  +held: Maybe<&2, P.Fronts>,
  +nx: Up.Next,
  +listing: W.Listing,
  first: List<&2, W.Judged>,
  ls: List<&2, W.Judged>
) -> P.Doc:
  +moved = W.listing.of(nx, listing)
  P.decide.with(P.fronts.or(held, moved), W.Inputs{Up.next.model(nx), Up.next.stop(nx), moved,
    List.append(&2, W.Judged, P.lean(first), ls)})

# and with the names read here
def doc.judged(+nx: Up.Next, +listing: W.Listing, first: List<&2, W.Judged>, ls: List<&2, W.Judged>) -> P.Doc:
  doc.judged.with(None{}, nx, listing, first, ls)

# and the plan
def plan.judged.with(
  +held: Maybe<&2, P.Fronts>,
  +nx: Up.Next,
  +listing: W.Listing,
  cs: List<&2, String>,
  +first: List<&2, W.Judged>,
  jd: Judged
) -> P.Plan:
  Judged{js, ls} = jd
  P.made(nx, cs, List.append(&2, W.Judged, first, js), doc.judged.with(held, nx, listing, first, ls))

# and with the names read here
def plan.judged(
  +nx: Up.Next,
  +listing: W.Listing,
  cs: List<&2, String>,
  +first: List<&2, W.Judged>,
  jd: Judged
) -> P.Plan:
  plan.judged.with(None{}, nx, listing, cs, first, jd)

# the answers to the upgrade's own trees, judged
def trees.judged(+nx: Up.Next) -> List<&2, W.Judged>:
  W.judge(W.next.origins(nx), W.next.hub(nx), trees(nx))

# the plan (`P.plan.of`)
def plan.with(+held: Maybe<&2, P.Fronts>, +nx: Up.Next, +listing: W.Listing, +hs: List<&2, Heard>) -> P.Plan:
  plan.judged.with(held, nx, listing, P.fetched(List.append(&2, W.Reply, trees(nx), replies(hs))), trees.judged(nx),
    judge(W.next.origins(nx), W.next.hub(nx), hs))

# and with the names read here
def plan(+nx: Up.Next, +listing: W.Listing, +hs: List<&2, Heard>) -> P.Plan:
  plan.with(None{}, nx, listing, hs)

def step.names.with(
  +held: Maybe<&2, P.Fronts>,
  names: List<&2, W.Ask>,
  +nx: Up.Next,
  +listing: W.Listing,
  +hs: List<&2, Heard>
) -> P.Step:
  match names:
    case []:
      P.Run{plan.with(held, nx, listing, hs)}
    case h <> t:
      P.Asking{[], [], h <> t}

# and with the names read here
def step.names(names: List<&2, W.Ask>, +nx: Up.Next, +listing: W.Listing, +hs: List<&2, Heard>) -> P.Step:
  step.names.with(None{}, names, nx, listing, hs)

def step.pkgs.with(
  +held: Maybe<&2, P.Fronts>,
  asks: List<&2, W.Ask>,
  names: List<&2, W.Ask>,
  +nx: Up.Next,
  +listing: W.Listing,
  +hs: List<&2, Heard>
) -> P.Step:
  match asks:
    case []:
      step.names.with(held, names, nx, listing, hs)
    case h <> t:
      P.Asking{h <> t, [], names}

# and with the names read here
def step.pkgs(
  asks: List<&2, W.Ask>,
  names: List<&2, W.Ask>,
  +nx: Up.Next,
  +listing: W.Listing,
  +hs: List<&2, Heard>
) -> P.Step:
  step.pkgs.with(None{}, asks, names, nx, listing, hs)

def step.open.with(
  +held: Maybe<&2, P.Fronts>,
  open: P.Open,
  +nx: Up.Next,
  +listing: W.Listing,
  +hs: List<&2, Heard>
) -> P.Step:
  P.Open{pkgs, names} = open
  step.pkgs.with(held, pkgs, names, nx, listing, hs)

# and with the names read here
def step.open(open: P.Open, +nx: Up.Next, +listing: W.Listing, +hs: List<&2, Heard>) -> P.Step:
  step.open.with(None{}, open, nx, listing, hs)

def step.ups.with(
  +held: Maybe<&2, P.Fronts>,
  ups: List<&2, Up.Ask>,
  +here: String,
  +nx: Up.Next,
  +listing: W.Listing,
  +hs: List<&2, Heard>
) -> P.Step:
  match ups:
    case []:
      step.open.with(held, open.with(held, here, nx, listing, hs), nx, listing, hs)
    case h <> t:
      P.Asking{[], P.queries(here, h <> t), []}

# and with the names read here
def step.ups(
  ups: List<&2, Up.Ask>,
  +here: String,
  +nx: Up.Next,
  +listing: W.Listing,
  +hs: List<&2, Heard>
) -> P.Step:
  step.ups.with(None{}, ups, here, nx, listing, hs)

# what the interpreter does next (`P.step`)
def step(hw: World) -> P.Step:
  World{+args, +ledger, +listing, _names, _read, +hs, ups} = hw
  +nx = W.next(args, ledger, ups)
  step.ups(Up.next.asks(nx), W.here.of(args), nx, listing, hs)

# `step` from the names the World holds (laws/LockReadsNamesOnce.bend)
def step.fronted(hw: World) -> P.Step:
  World{+args, +ledger, +listing, names, _read, +hs, ups} = hw
  +nx = W.next(args, ledger, ups)
  step.ups.with(P.fronts.moved(Up.next.swaps(nx), names), Up.next.asks(nx), W.here.of(args), nx, listing, hs)

# what a World still asks (`P.open`)
def asked(hw: World) -> P.Open:
  World{+args, +ledger, listing, _names, _read, hs, ups} = hw
  open(W.here.of(args), W.next(args, ledger, ups), listing, hs)

def decided.judged(+nx: Up.Next, listing: W.Listing, jd: Judged) -> P.Doc:
  Judged{_js, ls} = jd
  doc.judged(nx, listing, trees.judged(nx), ls)

# what a lock decides on a World (`P.decided`)
def decided(hw: World) -> P.Doc:
  World{+args, +ledger, listing, _names, _read, hs, ups} = hw
  +nx = W.next(args, ledger, ups)
  decided.judged(nx, listing, judge(W.next.origins(nx), W.next.hub(nx), hs))
