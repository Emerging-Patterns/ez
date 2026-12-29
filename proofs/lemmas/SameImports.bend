# two lists of committed sources that import the same packages, by hash and
# by name, are one to a plain lock: it asks the same questions over either,
# and ends on the same plan
import Base
import ../../src/lock/world.bend as W
import ../../src/lock/book.bend as Book
import ../../src/lock/up.bend as Up
import ../../src/lock/lock.bend as L
import ../../src/lock/plan.bend as P
import ../../src/ledger/manifest.bend as M
import ./PlainLockShape.bend as M1
import ./LeanWalk.bend as N

# LAW: the walk is the same walk
law walk_same:
  for +led: M.Read
  for +fs: List<&2, W.Source>
  for +gs: List<&2, W.Source>
  for +ns: List<&2, L.Name>
  for +js: List<&2, W.Judged>
  for er: {P.roots(fs) == P.roots(gs) : List<&2, String>}
  for en: {P.roots.named(fs) == P.roots.named(gs) : List<&2, String>}
  {P.walk.of(led, W.Listed{fs}, ns, js) == P.walk.of(led, W.Listed{gs}, ns, js) : P.Walk}

def walk_same(led, fs, gs, ns, js, er, en):
  %er
    : {P.walk.of(led, W.Listed{fs}, ns, js)
      == (+queue = List.append(&2, String, _,
          L.name.hashes(ns, List.append(&2, String, P.roots.named(gs), L.ledger.tools(led))))
        P.walk(P.walk.fuel(queue, js), L.ledger.read(led), ns, js, P.Walk{queue, [], [], ""}))
      : P.Walk}
  %en
    : {P.walk.of(led, W.Listed{fs}, ns, js)
      == (+queue = List.append(&2, String, P.roots(fs),
          L.name.hashes(ns, List.append(&2, String, _, L.ledger.tools(led))))
        P.walk(P.walk.fuel(queue, js), L.ledger.read(led), ns, js, P.Walk{queue, [], [], ""}))
      : P.Walk}
  {==}

# the questions, and the lock's text, read the sources only through the walk
# and the names they import

# LAW: the packages a lock asks about are the same
law wants_same:
  for clean: Bool
  for +here: String
  for +led: M.Read
  for +fs: List<&2, W.Source>
  for +gs: List<&2, W.Source>
  for +js: List<&2, W.Judged>
  for er: {P.roots(fs) == P.roots(gs) : List<&2, String>}
  for en: {P.roots.named(fs) == P.roots.named(gs) : List<&2, String>}
  {P.wants.stop(clean, here, led, W.Listed{fs}, js) == P.wants.stop(clean, here, led, W.Listed{gs}, js)
    : List<&2, W.Ask>}

def wants_same(clean, here, led, fs, gs, js, er, en):
  match clean:
    case True{}:
      Equal.cong(P.Walk, List<&2, W.Ask>,
        wk => P.wants.gap(String.is_empty(P.need.why(led)), wk, here, L.ledger.read(led),
          M.hub_of(led)),
        P.walk.of(led, W.Listed{fs}, P.table(led, js), js),
        P.walk.of(led, W.Listed{gs}, P.table(led, js), js),
        walk_same(led, fs, gs, P.table(led, js), js, er, en))
    case False{}:
      {==}

# LAW: a walk leaves the same names to ask about
law names_bad_same:
  for clean: Bool
  for +led: M.Read
  for +fs: List<&2, W.Source>
  for +gs: List<&2, W.Source>
  for +ns: List<&2, L.Name>
  for +js: List<&2, W.Judged>
  for +packs: List<&2, L.Pack>
  for en: {P.roots.named(fs) == P.roots.named(gs) : List<&2, String>}
  {P.names.wants.bad(clean, led, W.Listed{fs}, ns, js, packs)
    == P.names.wants.bad(clean, led, W.Listed{gs}, ns, js, packs) : List<&2, W.Ask>}

def names_bad_same(clean, led, fs, gs, ns, js, packs, en):
  match clean:
    case True{}:
      Equal.cong(List<&2, String>, List<&2, W.Ask>,
        rs => P.names.ask(M.hub_of(led), js, P.names.open(ns, js, rs, P.named.far(led, js, packs))),
        P.roots.named(fs), P.roots.named(gs), en)
    case False{}:
      {==}

law names_walk_same:
  for wk: P.Walk
  for +led: M.Read
  for +fs: List<&2, W.Source>
  for +gs: List<&2, W.Source>
  for +ns: List<&2, L.Name>
  for +js: List<&2, W.Judged>
  for en: {P.roots.named(fs) == P.roots.named(gs) : List<&2, String>}
  {P.names.wants.walk(wk, led, W.Listed{fs}, ns, js)
    == P.names.wants.walk(wk, led, W.Listed{gs}, ns, js) : List<&2, W.Ask>}

def names_walk_same(wk, led, fs, gs, ns, js, en):
  match wk:
    case P.Walk{_queue, +packs, _asks, +bad}:
      names_bad_same(String.is_empty(bad), led, fs, gs, ns, js, packs, en)

law names_gap_same:
  for clean: Bool
  for +led: M.Read
  for +fs: List<&2, W.Source>
  for +gs: List<&2, W.Source>
  for +js: List<&2, W.Judged>
  for er: {P.roots(fs) == P.roots(gs) : List<&2, String>}
  for +en: {P.roots.named(fs) == P.roots.named(gs) : List<&2, String>}
  {P.names.wants.gap(clean, led, W.Listed{fs}, js) == P.names.wants.gap(clean, led, W.Listed{gs}, js)
    : List<&2, W.Ask>}

def names_gap_same(clean, led, fs, gs, js, er, en):
  match clean:
    case True{}:
      +ns = P.table(led, js)
      %Equal.sym(P.Walk, P.walk.of(led, W.Listed{fs}, ns, js), P.walk.of(led, W.Listed{gs}, ns, js),
        walk_same(led, fs, gs, ns, js, er, en))
        : {P.names.wants.walk(_, led, W.Listed{fs}, ns, js)
          == P.names.wants.walk(P.walk.of(led, W.Listed{gs}, ns, js), led, W.Listed{gs}, ns, js)
          : List<&2, W.Ask>}
      names_walk_same(P.walk.of(led, W.Listed{gs}, ns, js), led, fs, gs, ns, js, en)
    case False{}:
      {==}

# LAW: the names a lock asks about are the same
law names_same:
  for clean: Bool
  for +led: M.Read
  for +fs: List<&2, W.Source>
  for +gs: List<&2, W.Source>
  for +js: List<&2, W.Judged>
  for er: {P.roots(fs) == P.roots(gs) : List<&2, String>}
  for +en: {P.roots.named(fs) == P.roots.named(gs) : List<&2, String>}
  {P.names.wants.stop(clean, led, W.Listed{fs}, js) == P.names.wants.stop(clean, led, W.Listed{gs}, js)
    : List<&2, W.Ask>}

def names_same(clean, led, fs, gs, js, er, en):
  match clean:
    case True{}:
      names_gap_same(String.is_empty(P.need.why(led)), led, fs, gs, js, er, en)
    case False{}:
      {==}

# LAW: a walk comes to the same lock, or the same refusal
law doc_bad_same:
  for clean: Bool
  for +bad: String
  for +asks: List<&2, String>
  for +led: M.Read
  for +fs: List<&2, W.Source>
  for +gs: List<&2, W.Source>
  for +ns: List<&2, L.Name>
  for +js: List<&2, W.Judged>
  for +packs: List<&2, L.Pack>
  for en: {P.roots.named(fs) == P.roots.named(gs) : List<&2, String>}
  {P.doc.bad(clean, bad, asks, led, W.Listed{fs}, ns, js, packs)
    == P.doc.bad(clean, bad, asks, led, W.Listed{gs}, ns, js, packs) : P.Doc}

def doc_bad_same(clean, bad, asks, led, fs, gs, ns, js, packs, en):
  match clean:
    case True{}:
      Equal.cong(List<&2, String>, P.Doc,
        rs => (
          +need = List.append(&2, String, rs, P.named.far(led, js, packs))
          +tools = P.reaches(ns, js, L.ledger.tools(led))
          +why = P.why.then(P.names.why(L.ledger.names(led), ns, js, rs, need), _u => P.reaches.why(tools))
          P.doc.named(String.is_empty(why), why, asks, L.name.pairs(ns, need), P.closures(tools), M.hub_of(led), packs,
            L.pins(led))),
        P.roots.named(fs), P.roots.named(gs), en)
    case False{}:
      {==}

law doc_walk_same:
  for wk: P.Walk
  for +led: M.Read
  for +fs: List<&2, W.Source>
  for +gs: List<&2, W.Source>
  for +ns: List<&2, L.Name>
  for +js: List<&2, W.Judged>
  for en: {P.roots.named(fs) == P.roots.named(gs) : List<&2, String>}
  {P.doc.walk(wk, led, W.Listed{fs}, ns, js) == P.doc.walk(wk, led, W.Listed{gs}, ns, js) : P.Doc}

def doc_walk_same(wk, led, fs, gs, ns, js, en):
  match wk:
    case P.Walk{_queue, +packs, +asks, +bad}:
      doc_bad_same(String.is_empty(bad), bad, asks, led, fs, gs, ns, js, packs, en)

law doc_gap_same:
  for clean: Bool
  for +gap: String
  for +wk: P.Walk
  for +led: M.Read
  for +fs: List<&2, W.Source>
  for +gs: List<&2, W.Source>
  for +ns: List<&2, L.Name>
  for +js: List<&2, W.Judged>
  for en: {P.roots.named(fs) == P.roots.named(gs) : List<&2, String>}
  {P.doc.gap(clean, gap, wk, led, W.Listed{fs}, ns, js)
    == P.doc.gap(clean, gap, wk, led, W.Listed{gs}, ns, js) : P.Doc}

def doc_gap_same(clean, gap, wk, led, fs, gs, ns, js, en):
  match clean:
    case True{}:
      doc_walk_same(wk, led, fs, gs, ns, js, en)
    case False{}:
      {==}

# LAW: a lock decides the same
law decide_same:
  for clean: Bool
  for +stop: String
  for +led: M.Read
  for +fs: List<&2, W.Source>
  for +gs: List<&2, W.Source>
  for +js: List<&2, W.Judged>
  for er: {P.roots(fs) == P.roots(gs) : List<&2, String>}
  for +en: {P.roots.named(fs) == P.roots.named(gs) : List<&2, String>}
  {P.decide.stop(clean, stop, led, W.Listed{fs}, js) == P.decide.stop(clean, stop, led, W.Listed{gs}, js)
    : P.Doc}

def decide_same(clean, stop, led, fs, gs, js, er, en):
  match clean:
    case True{}:
      +ns = P.table(led, js)
      +gap = P.need.why(led)
      %Equal.sym(P.Walk, P.walk.of(led, W.Listed{fs}, ns, js), P.walk.of(led, W.Listed{gs}, ns, js),
        walk_same(led, fs, gs, ns, js, er, en))
        : {P.doc.gap(String.is_empty(gap), gap, _, led, W.Listed{fs}, ns, js)
          == P.doc.gap(String.is_empty(gap), gap, P.walk.of(led, W.Listed{gs}, ns, js), led, W.Listed{gs}, ns, js)
          : P.Doc}
      doc_gap_same(String.is_empty(gap), gap, P.walk.of(led, W.Listed{gs}, ns, js), led, fs, gs, ns, js, en)
    case False{}:
      {==}

# the step and the plan, for a decision that writes nothing around the lock
# (`M1.bare`), which rewrites no source

# LAW: the plan is the same plan
law plan_of_same:
  for +nx: Up.Next
  for +fs: List<&2, W.Source>
  for +gs: List<&2, W.Source>
  for +replies: List<&2, W.Reply>
  for er: {P.roots(fs) == P.roots(gs) : List<&2, String>}
  for +en: {P.roots.named(fs) == P.roots.named(gs) : List<&2, String>}
  {P.plan.of(M1.bare(nx), W.Listed{fs}, replies) == P.plan.of(M1.bare(nx), W.Listed{gs}, replies)
    : P.Plan}

def plan_of_same(nx, fs, gs, replies, er, en):
  +js = W.judged.of(M1.bare(nx), replies)
  +stop = Up.next.stop(nx)
  Equal.cong(P.Doc, P.Plan, d => P.made(M1.bare(nx), P.fetched(W.replies.of(M1.bare(nx), replies)), js, d),
    P.decide.stop(String.is_empty(stop), stop, Up.next.model(nx), W.Listed{fs}, js),
    P.decide.stop(String.is_empty(stop), stop, Up.next.model(nx), W.Listed{gs}, js),
    decide_same(String.is_empty(stop), stop, Up.next.model(nx), fs, gs, js, er, en))

# LAW: with the same questions left, the step is the same step
law pkgs_same:
  for asks: List<&2, W.Ask>
  for names: List<&2, W.Ask>
  for +nx: Up.Next
  for +fs: List<&2, W.Source>
  for +gs: List<&2, W.Source>
  for +replies: List<&2, W.Reply>
  for er: {P.roots(fs) == P.roots(gs) : List<&2, String>}
  for +en: {P.roots.named(fs) == P.roots.named(gs) : List<&2, String>}
  {P.step.pkgs(asks, names, M1.bare(nx), W.Listed{fs}, replies)
    == P.step.pkgs(asks, names, M1.bare(nx), W.Listed{gs}, replies) : P.Step}

def pkgs_same(asks, names, nx, fs, gs, replies, er, en):
  match asks:
    case _h <> _t:
      {==}
    case []:
      match names:
        case _h <> _t:
          {==}
        case []:
          %Equal.sym(P.Plan, P.plan.lean(M1.bare(nx), W.Listed{fs}, replies),
            P.plan.of(M1.bare(nx), W.Listed{fs}, replies), N.plan_lean(M1.bare(nx), W.Listed{fs}, replies))
            : {P.Run{_} == P.Run{P.plan.lean(M1.bare(nx), W.Listed{gs}, replies)} : P.Step}
          %Equal.sym(P.Plan, P.plan.lean(M1.bare(nx), W.Listed{gs}, replies),
            P.plan.of(M1.bare(nx), W.Listed{gs}, replies), N.plan_lean(M1.bare(nx), W.Listed{gs}, replies))
            : {P.Run{P.plan.of(M1.bare(nx), W.Listed{fs}, replies)} == P.Run{_} : P.Step}
          Equal.cong(P.Plan, P.Step, pl => P.Run{pl},
            P.plan.of(M1.bare(nx), W.Listed{fs}, replies),
            P.plan.of(M1.bare(nx), W.Listed{gs}, replies), plan_of_same(nx, fs, gs, replies, er, en))

# LAW: and the questions are the same questions
law ups_same:
  for ups: List<&2, Up.Ask>
  for +here: String
  for +nx: Up.Next
  for +fs: List<&2, W.Source>
  for +gs: List<&2, W.Source>
  for +replies: List<&2, W.Reply>
  for +er: {P.roots(fs) == P.roots(gs) : List<&2, String>}
  for +en: {P.roots.named(fs) == P.roots.named(gs) : List<&2, String>}
  {P.step.ups(ups, here, M1.bare(nx), W.Listed{fs}, replies)
    == P.step.ups(ups, here, M1.bare(nx), W.Listed{gs}, replies) : P.Step}

def ups_same(ups, here, nx, fs, gs, replies, er, en):
  match ups:
    case _h <> _t:
      {==}
    case []:
      +led = Up.next.model(nx)
      +clean = String.is_empty(Up.next.stop(nx))
      +js = P.scan(W.replies.of(M1.bare(nx), replies))
      %Equal.sym(P.Step, P.step.ups([], here, M1.bare(nx), W.Listed{fs}, replies),
        P.step.pkgs(P.wants.stop(clean, here, led, W.Listed{fs}, js),
          P.names.wants.stop(clean, led, W.Listed{fs}, js), M1.bare(nx), W.Listed{fs}, replies),
        N.step_lean(here, M1.bare(nx), W.Listed{fs}, replies))
        : {_ == P.step.ups([], here, M1.bare(nx), W.Listed{gs}, replies) : P.Step}
      %Equal.sym(P.Step, P.step.ups([], here, M1.bare(nx), W.Listed{gs}, replies),
        P.step.pkgs(P.wants.stop(clean, here, led, W.Listed{gs}, js),
          P.names.wants.stop(clean, led, W.Listed{gs}, js), M1.bare(nx), W.Listed{gs}, replies),
        N.step_lean(here, M1.bare(nx), W.Listed{gs}, replies))
        : {P.step.pkgs(P.wants.stop(clean, here, led, W.Listed{fs}, js),
            P.names.wants.stop(clean, led, W.Listed{fs}, js), M1.bare(nx), W.Listed{fs}, replies) == _ : P.Step}
      %Equal.sym(List<&2, W.Ask>, P.wants.stop(clean, here, led, W.Listed{fs}, js),
        P.wants.stop(clean, here, led, W.Listed{gs}, js), wants_same(clean, here, led, fs, gs, js, er, en))
        : {P.step.pkgs(_, P.names.wants.stop(clean, led, W.Listed{fs}, js), M1.bare(nx),
            W.Listed{fs}, replies)
          == P.step.pkgs(P.wants.stop(clean, here, led, W.Listed{gs}, js),
            P.names.wants.stop(clean, led, W.Listed{gs}, js), M1.bare(nx), W.Listed{gs}, replies) : P.Step}
      %Equal.sym(List<&2, W.Ask>, P.names.wants.stop(clean, led, W.Listed{fs}, js),
        P.names.wants.stop(clean, led, W.Listed{gs}, js), names_same(clean, led, fs, gs, js, er, en))
        : {P.step.pkgs(P.wants.stop(clean, here, led, W.Listed{gs}, js), _, M1.bare(nx),
            W.Listed{fs}, replies)
          == P.step.pkgs(P.wants.stop(clean, here, led, W.Listed{gs}, js),
            P.names.wants.stop(clean, led, W.Listed{gs}, js), M1.bare(nx), W.Listed{gs}, replies) : P.Step}
      pkgs_same(P.wants.stop(clean, here, led, W.Listed{gs}, js), P.names.wants.stop(clean, led, W.Listed{gs}, js),
        nx, fs, gs, replies, er, en)

# a plain lock's World over some sources
def plain(
  +only: String,
  +here: String,
  ledger: Maybe<&2, Book.Book>,
  fs: List<&2, W.Source>,
  replies: List<&2, W.Reply>,
  ups: List<&2, Up.Reply>
) -> W.World:
  W.World{W.Args{False{}, only, here}, ledger, W.Listed{fs}, replies, ups}

# LAW: a plain lock takes the same step
law step_same:
  for +only: String
  for +here: String
  for +ledger: Maybe<&2, Book.Book>
  for +fs: List<&2, W.Source>
  for +gs: List<&2, W.Source>
  for +replies: List<&2, W.Reply>
  for +ups: List<&2, Up.Reply>
  for +er: {P.roots(fs) == P.roots(gs) : List<&2, String>}
  for +en: {P.roots.named(fs) == P.roots.named(gs) : List<&2, String>}
  {P.step(plain(only, here, ledger, fs, replies, ups)) == P.step(plain(only, here, ledger, gs, replies, ups))
    : P.Step}

def step_same(_only, here, ledger, fs, gs, replies, ups, er, en):
  %M1.plain_bare(ledger, ups)
    : {P.step.ups(Up.next.asks(_), here, _, W.Listed{fs}, replies)
      == P.step.ups(Up.next.asks(_), here, _, W.Listed{gs}, replies) : P.Step}
  ups_same(Up.next.asks(W.next.plain(ledger, ups)), here, W.next.plain(ledger, ups), fs, gs, replies, er, en)

# LAW: and comes to the same plan
law plan_same:
  for +only: String
  for +here: String
  for +ledger: Maybe<&2, Book.Book>
  for +fs: List<&2, W.Source>
  for +gs: List<&2, W.Source>
  for +replies: List<&2, W.Reply>
  for +ups: List<&2, Up.Reply>
  for er: {P.roots(fs) == P.roots(gs) : List<&2, String>}
  for +en: {P.roots.named(fs) == P.roots.named(gs) : List<&2, String>}
  {P.plan(plain(only, here, ledger, fs, replies, ups)) == P.plan(plain(only, here, ledger, gs, replies, ups))
    : P.Plan}

def plan_same(_only, _here, ledger, fs, gs, replies, ups, er, en):
  %M1.plain_bare(ledger, ups)
    : {P.plan.of(_, W.Listed{fs}, replies) == P.plan.of(_, W.Listed{gs}, replies) : P.Plan}
  plan_of_same(W.next.plain(ledger, ups), fs, gs, replies, er, en)

# LAW: and records the same packages
law packs_same:
  for +only: String
  for +here: String
  for +ledger: Maybe<&2, Book.Book>
  for +fs: List<&2, W.Source>
  for +gs: List<&2, W.Source>
  for +replies: List<&2, W.Reply>
  for +ups: List<&2, Up.Reply>
  for er: {P.roots(fs) == P.roots(gs) : List<&2, String>}
  for en: {P.roots.named(fs) == P.roots.named(gs) : List<&2, String>}
  {P.packs(plain(only, here, ledger, fs, replies, ups)) == P.packs(plain(only, here, ledger, gs, replies, ups))
    : List<&2, L.Pack>}

def packs_same(_only, _here, ledger, fs, gs, replies, ups, er, en):
  +nx = W.next.plain(ledger, ups)
  %M1.plain_bare(ledger, ups)
    : {P.packs.of(_, W.Listed{fs}, replies) == P.packs.of(_, W.Listed{gs}, replies) : List<&2, L.Pack>}
  +js = W.judged.of(M1.bare(nx), replies)
  +ns = P.table(Up.next.model(nx), js)
  Equal.cong(P.Walk, List<&2, L.Pack>, wk => P.walk.packs(wk),
    P.walk.of(Up.next.model(nx), W.Listed{fs}, ns, js),
    P.walk.of(Up.next.model(nx), W.Listed{gs}, ns, js), walk_same(Up.next.model(nx), fs, gs, ns, js, er, en))

# LAW: the package questions a World leaves open are the same
law wants_plain:
  for +only: String
  for +here: String
  for +ledger: Maybe<&2, Book.Book>
  for +fs: List<&2, W.Source>
  for +gs: List<&2, W.Source>
  for +replies: List<&2, W.Reply>
  for +ups: List<&2, Up.Reply>
  for er: {P.roots(fs) == P.roots(gs) : List<&2, String>}
  for en: {P.roots.named(fs) == P.roots.named(gs) : List<&2, String>}
  {P.wants(plain(only, here, ledger, fs, replies, ups)) == P.wants(plain(only, here, ledger, gs, replies, ups))
    : List<&2, W.Ask>}

def wants_plain(_only, here, ledger, fs, gs, replies, ups, er, en):
  +nx = W.next.plain(ledger, ups)
  %M1.plain_bare(ledger, ups)
    : {P.wants.of(here, _, W.Listed{fs}, replies) == P.wants.of(here, _, W.Listed{gs}, replies)
      : List<&2, W.Ask>}
  wants_same(String.is_empty(Up.next.stop(nx)), here, Up.next.model(nx), fs, gs,
    P.scan(W.replies.of(M1.bare(nx), replies)), er, en)

# LAW: and so are the name questions
law names_plain:
  for +only: String
  for +here: String
  for +ledger: Maybe<&2, Book.Book>
  for +fs: List<&2, W.Source>
  for +gs: List<&2, W.Source>
  for +replies: List<&2, W.Reply>
  for +ups: List<&2, Up.Reply>
  for er: {P.roots(fs) == P.roots(gs) : List<&2, String>}
  for +en: {P.roots.named(fs) == P.roots.named(gs) : List<&2, String>}
  {P.wants.names(plain(only, here, ledger, fs, replies, ups))
    == P.wants.names(plain(only, here, ledger, gs, replies, ups)) : List<&2, W.Ask>}

def names_plain(_only, _here, ledger, fs, gs, replies, ups, er, en):
  +nx = W.next.plain(ledger, ups)
  %M1.plain_bare(ledger, ups)
    : {P.names.wants.of(_, W.Listed{fs}, replies) == P.names.wants.of(_, W.Listed{gs}, replies)
      : List<&2, W.Ask>}
  names_same(String.is_empty(Up.next.stop(nx)), Up.next.model(nx), fs, gs,
    P.scan(W.replies.of(M1.bare(nx), replies)), er, en)

# LAW: and what is decided on it
law decide_plain:
  for +only: String
  for +here: String
  for +ledger: Maybe<&2, Book.Book>
  for +fs: List<&2, W.Source>
  for +gs: List<&2, W.Source>
  for +replies: List<&2, W.Reply>
  for +ups: List<&2, Up.Reply>
  for er: {P.roots(fs) == P.roots(gs) : List<&2, String>}
  for +en: {P.roots.named(fs) == P.roots.named(gs) : List<&2, String>}
  {P.decide(W.inputs(plain(only, here, ledger, fs, replies, ups)))
    == P.decide(W.inputs(plain(only, here, ledger, gs, replies, ups))) : P.Doc}

def decide_plain(_only, _here, ledger, fs, gs, replies, ups, er, en):
  +nx = W.next.plain(ledger, ups)
  +stop = Up.next.stop(nx)
  %M1.plain_bare(ledger, ups)
    : {P.decide(W.inputs.of(_, W.Listed{fs}, replies)) == P.decide(W.inputs.of(_, W.Listed{gs}, replies))
      : P.Doc}
  decide_same(String.is_empty(stop), stop, Up.next.model(nx), fs, gs, W.judged.of(M1.bare(nx), replies), er, en)

# LAW: one walk leaves the same questions open
law opens_plain:
  for +only: String
  for +here: String
  for +ledger: Maybe<&2, Book.Book>
  for +fs: List<&2, W.Source>
  for +gs: List<&2, W.Source>
  for +replies: List<&2, W.Reply>
  for +ups: List<&2, Up.Reply>
  for +er: {P.roots(fs) == P.roots(gs) : List<&2, String>}
  for +en: {P.roots.named(fs) == P.roots.named(gs) : List<&2, String>}
  {P.open(plain(only, here, ledger, fs, replies, ups)) == P.open(plain(only, here, ledger, gs, replies, ups))
    : P.Open}

def opens_plain(only, here, ledger, fs, gs, replies, ups, er, en):
  +w1 = plain(only, here, ledger, fs, replies, ups)
  +w2 = plain(only, here, ledger, gs, replies, ups)
  %Equal.sym(P.Open, P.open(w1), P.Open{P.wants(w1), P.wants.names(w1)}, N.open_world(w1))
    : {_ == P.open(w2) : P.Open}
  %Equal.sym(P.Open, P.open(w2), P.Open{P.wants(w2), P.wants.names(w2)}, N.open_world(w2))
    : {P.Open{P.wants(w1), P.wants.names(w1)} == _ : P.Open}
  %wants_plain(only, here, ledger, fs, gs, replies, ups, er, en)
    : {P.Open{P.wants(w1), P.wants.names(w1)} == P.Open{_, P.wants.names(w2)} : P.Open}
  Equal.cong(List<&2, W.Ask>, P.Open, ns => P.Open{P.wants(w1), ns}, P.wants.names(w1), P.wants.names(w2),
    names_plain(only, here, ledger, fs, gs, replies, ups, er, en))

# LAW: and the same lock decided
law decided_plain:
  for +only: String
  for +here: String
  for +ledger: Maybe<&2, Book.Book>
  for +fs: List<&2, W.Source>
  for +gs: List<&2, W.Source>
  for +replies: List<&2, W.Reply>
  for +ups: List<&2, Up.Reply>
  for er: {P.roots(fs) == P.roots(gs) : List<&2, String>}
  for en: {P.roots.named(fs) == P.roots.named(gs) : List<&2, String>}
  {P.decided(plain(only, here, ledger, fs, replies, ups)) == P.decided(plain(only, here, ledger, gs, replies, ups))
    : P.Doc}

def decided_plain(only, here, ledger, fs, gs, replies, ups, er, en):
  +i1 = W.inputs(plain(only, here, ledger, fs, replies, ups))
  +i2 = W.inputs(plain(only, here, ledger, gs, replies, ups))
  %Equal.sym(P.Doc, P.decide.lean(i1), P.decide(i1), N.decide_lean(i1))
    : {_ == P.decide.lean(i2) : P.Doc}
  %Equal.sym(P.Doc, P.decide.lean(i2), P.decide(i2), N.decide_lean(i2))
    : {P.decide(i1) == _ : P.Doc}
  decide_plain(only, here, ledger, fs, gs, replies, ups, er, en)
