# `ez doctor`'s World with what the planner reads of it more than once, worked
# out once: what the lock's text is, the names it records, and of every
# package's tree the texts that import a package. The doctor asks in rounds,
# and each round and the plan after them read all three. Each is kept beside
# what it was read from, with the proof that it is that reading, so a wrong
# one cannot be written down.
import Base
import ../ledger/manifest.bend as M
import ../toml/toml.bend as T
import ../lock/along.bend as Al
import ../lock/book.bend as Book
import ../lock/heard.bend as H
import ../lock/lock.bend as L
import ../lock/plan.bend as P
import ../lock/world.bend as W
import ../ws/doctor.bend as WD
import ./plan.bend as DP
import ./world.bend as DW

# the lock's text, None when there is none, what it turned out to be, the
# names it records, and the packages it took along
type Lock is Data:
  Lock{text: Maybe<&2, String>, locked: DP.Locked, names: List<&2, L.Name>, came: List<&2, Al.Came>,
    is_locked: {DP.locked.of(text) == locked : DP.Locked}, is_names: {DP.lock.names(text) == names : List<&2, L.Name>},
    is_came: {DP.lock.came(text) == came : List<&2, Al.Came>}}

# one question's answer. `Tree` is a package BEND_LIB held, and `texts` are
# its texts that import a package.
type Reply is Data:
  Other{reply: DW.Reply}
  Tree{ask: W.Ask, manifest: String, ss: List<&2, String>, texts: List<&2, String>,
    sifted: {P.importers(ss) == texts : List<&2, String>}}

# everything `ez doctor` reads (`DW.World`), so
type World is Data:
  World{cc: String, lib: String, ledger: Maybe<&2, Book.Book>, lock: Lock, replies: List<&2, Reply>}

# a lock's text and its one parse
def lock.parsed(+text: String, +toml: T.Toml, +parsed: {T.parse(text) == toml : T.Toml}) -> Lock:
  Lock{Some{text}, DP.locked.parsed(toml), L.names.valid(L.names(T.sects(toml))), Al.held(M.deps(T.sects(toml))),
    Equal.cong(T.Toml, DP.Locked, t => DP.locked.parsed(t), T.parse(text), toml, parsed),
    Equal.cong(T.Toml, List<&2, L.Name>, t => L.names.valid(L.names(T.sects(t))), T.parse(text), toml, parsed),
    Equal.cong(T.Toml, List<&2, Al.Came>, t => Al.held(M.deps(T.sects(t))), T.parse(text), toml, parsed)}

# a lock, read
def lock.of(got: Maybe<&2, String>) -> Lock:
  match got:
    case None{}:
      Lock{None{}, DP.Unlocked{}, [], [], {==}, {==}, {==}}
    case Some{+text}:
      lock.parsed(text, T.parse(text), {==})

def lock.text(lock: Lock) -> Maybe<&2, String>:
  Lock{text, _locked, _names, _came, _is_locked, _is_names, _is_came} = lock
  text

# the names it records
def lock.names(lock: Lock) -> List<&2, L.Name>:
  Lock{_text, _locked, names, _came, _is_locked, _is_names, _is_came} = lock
  names

# the packages it took along
def lock.came(lock: Lock) -> List<&2, Al.Came>:
  Lock{_text, _locked, _names, came, _is_locked, _is_names, _is_came} = lock
  came

# a tree's answer, its texts sifted
def of.tree(answer: DW.Answer, +ask: W.Ask) -> Reply:
  match answer:
    case DW.Laid{manifest, +ss}:
      Tree{ask, manifest, ss, P.importers(ss), {==}}
    case DW.Printed{ok, text}:
      Other{DW.Reply{DW.Tree{ask}, DW.Printed{ok, text}}}
    case DW.Listed{listing}:
      Other{DW.Reply{DW.Tree{ask}, DW.Listed{listing}}}
    case DW.Away{}:
      Other{DW.Reply{DW.Tree{ask}, DW.Away{}}}
    case DW.Held{got}:
      Other{DW.Reply{DW.Tree{ask}, DW.Held{got}}}

# an answer as it comes
def of(rp: DW.Reply) -> Reply:
  DW.Reply{ask, answer} = rp
  match ask:
    case DW.Tree{a}:
      of.tree(answer, a)
    case DW.Probe{name}:
      Other{DW.Reply{DW.Probe{name}, answer}}
    case DW.Lib{dir}:
      Other{DW.Reply{DW.Lib{dir}, answer}}
    case DW.Sources{}:
      Other{DW.Reply{DW.Sources{}, answer}}
    case DW.Name{nv}:
      Other{DW.Reply{DW.Name{nv}, answer}}

# answers as they come
def all(rs: List<&2, DW.Reply>) -> List<&2, Reply>:
  match rs:
    case []:
      []
    case h <> t:
      of(h) <> all(t)

# the answer alone
def reply(kept: Reply) -> DW.Reply:
  match kept:
    case Other{rp}:
      rp
    case Tree{ask, manifest, ss, _texts, _sifted}:
      DW.Reply{DW.Tree{ask}, DW.Laid{manifest, ss}}

# the answers alone, in their order
def replies(ks: List<&2, Reply>) -> List<&2, DW.Reply>:
  match ks:
    case []:
      []
    case h <> t:
      reply(h) <> replies(t)

# the World alone
def world(kw: World) -> DW.World:
  World{cc, lib, ledger, lock, ks} = kw
  DW.World{cc, lib, ledger, lock.text(lock), replies(ks)}

# a World, its parts read once
def start(world: DW.World) -> World:
  DW.World{cc, lib, ledger, lock, rs} = world
  World{cc, lib, ledger, lock.of(lock), all(rs)}

# the World with more answers in it
def more(kw: World, rs: List<&2, DW.Reply>) -> World:
  World{cc, lib, ledger, lock, ks} = kw
  World{cc, lib, ledger, lock, List.append(&2, Reply, ks, all(rs))}

# ---------------------------------------------------------------------------
# the World the lock planner is put to (`DP.relock`)

# a tree as the lock's answer (`DP.trees`), ahead of the rest
def tree.put(kept: Reply, rest: List<&2, H.Heard>) -> List<&2, H.Heard>:
  match kept:
    case Other{rp}:
      DW.Reply{ask, answer} = rp
      List.append(&2, H.Heard, H.all(DP.tree.reply(ask, answer, [])), rest)
    case Tree{+ask, manifest, ss, texts, sifted}:
      H.Read{ask, DP.tree.how(DP.ask.src(ask)), manifest, ss, texts, sifted} <> rest

# every tree, so
def trees(ks: List<&2, Reply>) -> List<&2, H.Heard>:
  match ks:
    case []:
      []
    case h <> t:
      tree.put(h, trees(t))

# the lock as the answer to the lock's own question
def lock.heard(lock: Lock) -> H.Heard:
  Lock{text, _locked, names, _came, _is_locked, is_names, _is_came} = lock
  match text:
    case None{}:
      H.lock(W.Lock{}, H.hold(""))
    case Some{t}:
      H.Lock{W.Lock{}, t, names, is_names}

# that World, over the sources git listed
def relock(ledger: Maybe<&2, Book.Book>, +lock: Lock, +ks: List<&2, Reply>, fs: List<&2, W.Source>) -> H.World:
  H.world.bare(W.Args{False{}, "", ""}, Al.ledger(ledger, lock.came(lock)), W.Listed{P.sift(fs)},
    List.append(&2, H.Heard, trees(ks), lock.heard(lock) <> H.all(DP.held(replies(ks)))), [])

# ---------------------------------------------------------------------------
# the step

# the lock check's line, over the sources git listed (`DP.fresh.listing`)
def fresh.listing(
  listing: W.Listing,
  ledger: Maybe<&2, Book.Book>,
  lock: Lock,
  +ks: List<&2, Reply>,
  +text: String
) -> List<&2, DP.Note>:
  match listing:
    case W.Unlisted{_why}:
      []
    case W.Listed{fs}:
      +hw = relock(ledger, lock, ks, fs)
      [DP.fresh.open(H.asked(hw), _u => H.decided(hw), text)]

# and as they were heard (`DP.fresh.heard`)
def fresh.heard(
  got: DW.Heard,
  ledger: Maybe<&2, Book.Book>,
  lock: Lock,
  +ks: List<&2, Reply>,
  +text: String
) -> List<&2, DP.Note>:
  match got:
    case DW.Open{}:
      []
    case DW.Heard{answer}:
      match answer:
        case DW.Listed{listing}:
          fresh.listing(listing, ledger, lock, ks, text)
        case _:
          []

# and over the lock, when there is one (`DP.checked`)
def fresh.notes(
  text: Maybe<&2, String>,
  ledger: Maybe<&2, Book.Book>,
  lock: Lock,
  +ks: List<&2, Reply>
) -> List<&2, DP.Note>:
  match text:
    case None{}:
      []
    case Some{t}:
      fresh.heard(DW.heard(replies(ks), DW.Sources{}), ledger, lock, ks, t)

# the lock planner's questions, over the sources git listed
# (`DP.trees.listing`)
def trees.listing(
  listing: W.Listing,
  ledger: Maybe<&2, Book.Book>,
  lock: Lock,
  +ks: List<&2, Reply>
) -> List<&2, DW.Ask>:
  match listing:
    case W.Unlisted{_why}:
      []
    case W.Listed{fs}:
      DP.trees.open(H.asked(relock(ledger, lock, ks, fs)))

# and as they were heard (`DP.trees.heard`)
def trees.heard(got: DW.Heard, ledger: Maybe<&2, Book.Book>, lock: Lock, +ks: List<&2, Reply>) -> List<&2, DW.Ask>:
  match got:
    case DW.Open{}:
      []
    case DW.Heard{answer}:
      match answer:
        case DW.Listed{listing}:
          trees.listing(listing, ledger, lock, ks)
        case _:
          []

# and over the lock, when there is one (`DP.trees.of`)
def trees.of(
  text: Maybe<&2, String>,
  ledger: Maybe<&2, Book.Book>,
  lock: Lock,
  +ks: List<&2, Reply>
) -> List<&2, DW.Ask>:
  match text:
    case None{}:
      []
    case Some{_t}:
      trees.heard(DW.heard(replies(ks), DW.Sources{}), ledger, lock, ks)

# the questions still open (`DP.wants`)
def wants(kw: World) -> List<&2, DW.Ask>:
  World{+cc, +lib, +ledger, +lock, +ks} = kw
  Lock{+text, locked, names, _came, _is_locked, _is_names, _is_came} = lock
  DP.open(List.append(&2, DW.Ask, DP.asks.lines(DP.ledger.seen(DW.read.of(ledger)), cc, lib, locked, names),
    trees.of(text, ledger, lock, ks)), replies(ks))

# every line said, the toolchain's first and the lock check's last, before the
# reports of the imports (`DP.head.notes`)
def head(kw: World) -> List<&2, DP.Note>:
  World{+cc, +lib, +ledger, +lock, +ks} = kw
  Lock{+text, +locked, +names, _came, _is_locked, _is_names, _is_came} = lock
  DP.head.lines(DP.ledger.seen(DW.read.of(ledger)), cc, lib, locked, names, replies(ks),
    fresh.notes(text, ledger, lock, ks))

# the questions the two lines about the lock still leave open: the lock
# check's own, and nothing of the toolchain or BEND_LIB's listing, which they
# do not read
def lock.wants(kw: World) -> List<&2, DW.Ask>:
  World{_cc, _lib, +ledger, +lock, +ks} = kw
  Lock{+text, _locked, _names, _came, _is_locked, _is_names, _is_came} = lock
  DP.open(trees.of(text, ledger, lock, ks), replies(ks))

# what doctor says of the lock: what it amounts to, and whether it is the one
# `ez lock` would write (`DP.lock.note`, `DP.checked`). `ez publish` refuses
# on a wrong one of these (`lines.wrong`, laws/PublishNeedsCurrentLock.bend).
def lock.judged(kw: World) -> List<&2, DP.Note>:
  World{_cc, _lib, +ledger, +lock, +ks} = kw
  Lock{+text, +locked, _names, _came, _is_locked, _is_names, _is_came} = lock
  DP.lock.note(DP.deps.count(DP.ledger.seen(DW.read.of(ledger))), locked) <> fresh.notes(text, ledger, lock, ks)

# the lines among notes that say something is wrong, indented as a refusal
# lists them
def lines.wrong(ns: List<&2, DP.Note>) -> List<&2, String>:
  match ns:
    case []:
      []
    case DP.Note{wrong, text} <> t:
      +rest = lines.wrong(t)
      Bool.pick(List<&2, String>, wrong, ("  " ++ text) <> rest, rest)

# `ez doctor`'s plan (`WD.plan`)
def plan(back: WD.Back, +kw: World) -> P.Plan:
  match back:
    case WD.Alone{}:
      DP.plan.notes(List.append(&2, DP.Note, head(kw),
        DP.imports.notes(DP.ledger.seen(DW.read(world(kw))), DW.sources(world(kw)))))
    case WD.Back{+book, +found, +why}:
      DP.plan.notes(List.append(&2, DP.Note, head(kw), WD.tail(why, book, found, world(kw))))

# what the interpreter does next (`WD.step`)
def step(back: WD.Back, +kw: World) -> DP.Step:
  DP.step.asks(wants(kw), _u => plan(back, kw))
