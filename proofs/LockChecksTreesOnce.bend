# proofs of laws/LockChecksTreesOnce.bend
import Base
import ../src/toml/toml.bend as T
import ../src/pkg/pkg.bend as K
import ../src/hub/hub.bend as Web
import ../src/lock/lock.bend as L
import ../src/lock/world.bend as W
import ../src/lock/up.bend as Up
import ../src/lock/plan.bend as P
import ../src/lock/heard.bend as H
import ../src/ws/up.bend as U
import ../laws/LockChecksTreesOnce.bend as Laws
import ../laws/LockReadsNamesOnce.bend as Once
import ./LockReadsNamesOnce.bend as POnce
import ./lemmas/NamesGiven.bend as Given
import ./lemmas/RootNamesGiven.bend as Root

# ---------------------------------------------------------------------------
# reading a tree

law passed_same:
  for verdict: W.Verdict
  for heard: H.Heard
  for +ask: W.Ask
  for +manifest: String
  for +ss: List<&2, String>
  for e: {H.reply(heard) == W.Reply{ask, W.Got{W.Served{True{}}, manifest, ss}} : W.Reply}
  {Laws.kept(H.laid.passed(verdict, heard)) == Laws.replied(W.laid.judged(verdict, manifest, ss), ask)
    : Maybe<&2, W.Reply>}

def passed_same(verdict, heard, ask, manifest, ss, e):
  match verdict:
    case W.No{_why}:
      {==}
    case W.Named{_names}:
      {==}
    case W.Ok{_fs, _ss}:
      Equal.cong(W.Reply, Maybe<&2, W.Reply>, rp => Some{rp}, H.reply(heard),
        W.Reply{ask, W.Got{W.Served{True{}}, manifest, ss}}, e)

law recorded_same:
  for known: Bool
  for +ask: W.Ask
  for +manifest: String
  for +ss: List<&2, String>
  {Laws.kept(H.laid.recorded(known, ask, manifest, ss))
    == Laws.replied(W.laid.recorded(known, W.ask.hash(ask), manifest, ss), ask) : Maybe<&2, W.Reply>}

def recorded_same(known, ask, manifest, ss):
  match known:
    case False{}:
      {==}
    case True{}:
      passed_same(W.body(W.ask.hash(ask), manifest, ss), H.tree(ask, W.Served{True{}}, manifest, ss), ask, manifest,
        ss, {==})

def Laws.kept_lock_answers(_text, _ask):
  {==}

def Laws.kept_tree_answers(text, hub, ask, manifest, ss):
  recorded_same(L.records.hub(T.sects(T.parse(text)), hub, W.ask.hash(ask)), ask, manifest, ss)

# ---------------------------------------------------------------------------
# what a round reads

# LAW: a package in front is read by the texts kept beside it
law scan_put:
  for +ask: W.Ask
  for +ss: List<&2, String>
  for +texts: List<&2, String>
  for +t: List<&2, H.Heard>
  for sifted: {P.importers(ss) == texts : List<&2, String>}
  for e: {H.scan(t) == P.lean(P.scan(H.replies(t))) : List<&2, W.Judged>}
  {W.Judged{W.ask.hash(ask), W.Ok{[], texts}} <> H.scan(t)
    == W.Judged{W.ask.hash(ask), W.Ok{[], P.importers(ss)}} <> P.lean(P.scan(H.replies(t))) : List<&2, W.Judged>}

def scan_put(ask, ss, texts, t, sifted, e):
  %Equal.sym(List<&2, String>, P.importers(ss), texts, sifted)
    : {W.Judged{W.ask.hash(ask), W.Ok{[], texts}} <> H.scan(t)
      == W.Judged{W.ask.hash(ask), W.Ok{[], _}} <> P.lean(P.scan(H.replies(t))) : List<&2, W.Judged>}
  Equal.cong(List<&2, W.Judged>, List<&2, W.Judged>,
    rest => W.Judged{W.ask.hash(ask), W.Ok{[], texts}} <> rest,
    H.scan(t), P.lean(P.scan(H.replies(t))), e)

# LAW: a round reads each answer as it would alone
law scan_same:
  for hs: List<&2, H.Heard>
  {H.scan(hs) == P.lean(P.scan(H.replies(hs))) : List<&2, W.Judged>}

def scan_same(hs):
  match hs:
    case []:
      {==}
    case h <> +t:
      match h:
        case H.Plain{rp}:
          match rp:
            case W.Reply{+ask, +answer}:
              Equal.cong(List<&2, W.Judged>, List<&2, W.Judged>,
                rest => W.Judged{W.ask.hash(ask), P.lean.verdict(P.scan.one(W.ask.hash(ask), P.ask.hub(ask), answer))}
                  <> rest,
                H.scan(t), P.lean(P.scan(H.replies(t))), scan_same(t))
        case H.Lock{+ask, +text, +names, read}:
          %Equal.sym(List<&2, L.Name>, L.names.read(text), names, read)
            : {W.Judged{W.ask.hash(ask), W.Named{names}} <> H.scan(t)
              == W.Judged{W.ask.hash(ask), W.Named{_}} <> P.lean(P.scan(H.replies(t))) : List<&2, W.Judged>}
          Equal.cong(List<&2, W.Judged>, List<&2, W.Judged>,
            rest => W.Judged{W.ask.hash(ask), W.Named{names}} <> rest,
            H.scan(t), P.lean(P.scan(H.replies(t))), scan_same(t))
        case H.Read{+ask, _how, _manifest, +ss, +texts, sifted}:
          scan_put(ask, ss, texts, t, sifted, scan_same(t))
        case H.Tree{+ask, _how, _manifest, +ss, _verdict, +texts, _checked, sifted}:
          scan_put(ask, ss, texts, t, sifted, scan_same(t))

# LAW: answers scanned one after another are scanned together
law scan_append:
  for xs: List<&2, W.Reply>
  for +ys: List<&2, W.Reply>
  {P.lean(P.scan(List.append(&2, W.Reply, xs, ys)))
    == List.append(&2, W.Judged, P.lean(P.scan(xs)), P.lean(P.scan(ys))) : List<&2, W.Judged>}

def scan_append(xs, ys):
  match xs:
    case []:
      {==}
    case h <> +t:
      match h:
        case W.Reply{+ask, +answer}:
          Equal.cong(List<&2, W.Judged>, List<&2, W.Judged>,
            rest => W.Judged{W.ask.hash(ask), P.lean.verdict(P.scan.one(W.ask.hash(ask), P.ask.hub(ask), answer))}
              <> rest,
            P.lean(P.scan(List.append(&2, W.Reply, t, ys))),
            List.append(&2, W.Judged, P.lean(P.scan(t)), P.lean(P.scan(ys))), scan_append(t, ys))

# LAW: so a round asks the same
law open_same:
  for +here: String
  for +nx: Up.Next
  for +listing: W.Listing
  for +hs: List<&2, H.Heard>
  {H.open(here, nx, listing, hs) == P.open.of(here, nx, listing, H.replies(hs)) : P.Open}

def open_same(here, nx, listing, hs):
  +clean = String.is_empty(Up.next.stop(nx))
  +led = Up.next.model(nx)
  +ls = W.listing.of(nx, listing)
  +first = P.lean(P.scan(H.trees(nx)))
  %Equal.sym(List<&2, W.Judged>, P.lean(P.scan(List.append(&2, W.Reply, H.trees(nx), H.replies(hs)))),
    List.append(&2, W.Judged, first, P.lean(P.scan(H.replies(hs)))), scan_append(H.trees(nx), H.replies(hs)))
    : {H.open(here, nx, listing, hs) == P.open.stop(clean, here, led, ls, _) : P.Open}
  Equal.cong(List<&2, W.Judged>, P.Open,
    js => P.open.stop(clean, here, led, ls, List.append(&2, W.Judged, first, js)),
    H.scan(hs), P.lean(P.scan(H.replies(hs))), scan_same(hs))

# ---------------------------------------------------------------------------
# what the lock is decided on

# LAW: a kept verdict is the one the ledger's source would have the tree
# judged to
law tree_same:
  for src: L.Src
  for how: W.How
  for verdict: W.Verdict
  for +hash: String
  for +manifest: String
  for +ss: List<&2, String>
  for e: {W.body(hash, manifest, ss) == verdict : W.Verdict}
  {H.accept.tree(src, how, verdict, hash, manifest, ss) == W.accept.src(src, how, hash, manifest, ss) : W.Verdict}

def tree_same(src, how, verdict, hash, manifest, ss, e):
  match src:
    case L.Hub{}:
      match how:
        case W.Served{_held}:
          Equal.sym(W.Verdict, W.body(hash, manifest, ss), verdict, e)
        case W.Lib{}:
          {==}
        case W.Clone{_got}:
          {==}
    case L.Git{_url, _rev, _entry, _root, _nar, _tag}:
      {==}
    case L.Member{_path, _entry}:
      {==}

# LAW: a check that passed holds the texts it was given
law laid_keeps:
  for ok: Bool
  for +hash: String
  for +fs: List<&2, K.Item>
  for +ss: List<&2, String>
  {P.lean.verdict(W.body.laid(ok, hash, fs, ss)) == H.lean.verdict(Some{P.importers(ss)}, W.body.laid(ok, hash, fs, ss))
    : W.Verdict}

def laid_keeps(ok, _hash, _fs, _ss):
  match ok:
    case True{}:
      {==}
    case False{}:
      {==}

law sums_keeps:
  for ok: Bool
  for +hash: String
  for +fs: List<&2, K.Item>
  for +ss: List<&2, String>
  {P.lean.verdict(W.body.sums(ok, hash, fs, ss)) == H.lean.verdict(Some{P.importers(ss)}, W.body.sums(ok, hash, fs, ss))
    : W.Verdict}

def sums_keeps(ok, hash, fs, ss):
  match ok:
    case True{}:
      laid_keeps(String.eq(hash, K.hash_of(K.files_of(fs))), hash, fs, ss)
    case False{}:
      {==}

law escape_keeps:
  for clean: Bool
  for +bad: String
  for +hash: String
  for +fs: List<&2, K.Item>
  for +ss: List<&2, String>
  {P.lean.verdict(W.body.escape.go(clean, bad, hash, fs, ss))
    == H.lean.verdict(Some{P.importers(ss)}, W.body.escape.go(clean, bad, hash, fs, ss)) : W.Verdict}

def escape_keeps(clean, _bad, hash, fs, ss):
  match clean:
    case True{}:
      sums_keeps(W.sums.ok(fs, ss), hash, fs, ss)
    case False{}:
      {==}

law named_keeps:
  for ok: Bool
  for +hash: String
  for +manifest: String
  for +ss: List<&2, String>
  {P.lean.verdict(W.body.named(ok, hash, manifest, ss))
    == H.lean.verdict(Some{P.importers(ss)}, W.body.named(ok, hash, manifest, ss)) : W.Verdict}

def named_keeps(ok, hash, manifest, ss):
  match ok:
    case True{}:
      +fs = L.manifest.files(String.lines(manifest))
      escape_keeps(String.is_empty(K.escaped(fs)), K.escaped(fs), hash, fs, ss)
    case False{}:
      {==}

# LAW: so a kept verdict with only the texts that import a package is known
# from those texts
law lean_same:
  for src: L.Src
  for how: W.How
  for +verdict: W.Verdict
  for +texts: List<&2, String>
  for +hash: String
  for +manifest: String
  for +ss: List<&2, String>
  for checked: {W.body(hash, manifest, ss) == verdict : W.Verdict}
  for sifted: {P.importers(ss) == texts : List<&2, String>}
  {H.lean.verdict(H.texts.known(src, how, texts), H.accept.tree(src, how, verdict, hash, manifest, ss))
    == P.lean.verdict(H.accept.tree(src, how, verdict, hash, manifest, ss)) : W.Verdict}

def lean_same(src, how, verdict, texts, hash, manifest, ss, checked, sifted):
  match src:
    case L.Git{_url, _rev, _entry, _root, _nar, _tag}:
      {==}
    case L.Member{_path, _entry}:
      {==}
    case L.Hub{}:
      match how:
        case W.Lib{}:
          {==}
        case W.Clone{_got}:
          {==}
        case W.Served{_held}:
          %checked
            : {H.lean.verdict(Some{texts}, _) == P.lean.verdict(_) : W.Verdict}
          %sifted
            : {H.lean.verdict(Some{_}, W.body(hash, manifest, ss)) == P.lean.verdict(W.body(hash, manifest, ss))
              : W.Verdict}
          Equal.sym(W.Verdict, P.lean.verdict(W.body(hash, manifest, ss)),
            H.lean.verdict(Some{P.importers(ss)}, W.body(hash, manifest, ss)),
            named_keeps(Web.matches(L.want(hash), manifest), hash, manifest, ss))

# the answers judged alone, and the same with only the texts that import a
# package
def alone(+js: List<&2, W.Judged>) -> H.Judged:
  H.Judged{js, P.lean(js)}

# LAW: a verdict put in front is one more judged alone
law put_same:
  for +hash: String
  for +verdict: W.Verdict
  for known: Maybe<&2, List<&2, String>>
  for +js: List<&2, W.Judged>
  for e: {H.lean.verdict(known, verdict) == P.lean.verdict(verdict) : W.Verdict}
  {H.judge.put(hash, verdict, known, alone(js)) == alone(W.Judged{hash, verdict} <> js) : H.Judged}

def put_same(hash, verdict, known, js, e):
  Equal.cong(W.Verdict, H.Judged, v => H.Judged{W.Judged{hash, verdict} <> js, W.Judged{hash, v} <> P.lean(js)},
    H.lean.verdict(known, verdict), P.lean.verdict(verdict), e)

# LAW: verdicts one after another are leaned together
law lean_append:
  for xs: List<&2, W.Judged>
  for +ys: List<&2, W.Judged>
  {P.lean(List.append(&2, W.Judged, xs, ys)) == List.append(&2, W.Judged, P.lean(xs), P.lean(ys))
    : List<&2, W.Judged>}

def lean_append(xs, ys):
  match xs:
    case []:
      {==}
    case W.Judged{+h, +v} <> +t:
      Equal.cong(List<&2, W.Judged>, List<&2, W.Judged>, rest => W.Judged{h, P.lean.verdict(v)} <> rest,
        P.lean(List.append(&2, W.Judged, t, ys)), List.append(&2, W.Judged, P.lean(t), P.lean(ys)),
        lean_append(t, ys))

# LAW: an answer in front is judged as it would be alone
law one_same:
  for +orgs: List<&2, L.Origin>
  for +hub: String
  for heard: H.Heard
  for +rs: List<&2, W.Reply>
  {H.judge.one(orgs, hub, heard, alone(W.judge(orgs, hub, rs)))
    == alone(W.judge(orgs, hub, H.reply(heard) <> rs)) : H.Judged}

def one_same(orgs, hub, heard, rs):
  match heard:
    case H.Plain{rp}:
      match rp:
        case W.Reply{+ask, +answer}:
          put_same(W.ask.hash(ask), W.accept(orgs, hub, W.ask.hash(ask), answer), None{}, W.judge(orgs, hub, rs), {==})
    case H.Lock{+ask, +text, +names, read}:
      +js = W.judge(orgs, hub, rs)
      %Equal.sym(List<&2, L.Name>, L.names.read(text), names, read)
        : {H.judge.put(W.ask.hash(ask), W.Named{names}, None{}, alone(js))
          == alone(W.Judged{W.ask.hash(ask), W.Named{_}} <> js) : H.Judged}
      put_same(W.ask.hash(ask), W.Named{names}, None{}, js, {==})
    case H.Read{+ask, +how, +manifest, +ss, +texts, sifted}:
      +js = W.judge(orgs, hub, rs)
      +hash = W.ask.hash(ask)
      +src = L.origin(orgs, hash)
      +body = W.body(hash, manifest, ss)
      put_same(hash, W.accept.src(src, how, hash, manifest, ss), H.texts.known(src, how, texts), js,
        (%tree_same(src, how, body, hash, manifest, ss, {==})
          : {H.lean.verdict(H.texts.known(src, how, texts), _) == P.lean.verdict(_) : W.Verdict}
        lean_same(src, how, body, texts, hash, manifest, ss, {==}, sifted)))
    case H.Tree{+ask, +how, +manifest, +ss, +verdict, +texts, +checked, sifted}:
      +js = W.judge(orgs, hub, rs)
      +hash = W.ask.hash(ask)
      +src = L.origin(orgs, hash)
      +got = H.accept.tree(src, how, verdict, hash, manifest, ss)
      %tree_same(src, how, verdict, hash, manifest, ss, checked)
        : {H.judge.put(hash, got, H.texts.known(src, how, texts), alone(js))
          == alone(W.Judged{hash, _} <> js) : H.Judged}
      put_same(hash, got, H.texts.known(src, how, texts), js,
        lean_same(src, how, verdict, texts, hash, manifest, ss, checked, sifted))

# LAW: so every answer is judged as it would be alone
law judge_same:
  for +orgs: List<&2, L.Origin>
  for +hub: String
  for hs: List<&2, H.Heard>
  {H.judge(orgs, hub, hs) == alone(W.judge(orgs, hub, H.replies(hs))) : H.Judged}

def judge_same(orgs, hub, hs):
  match hs:
    case []:
      {==}
    case +h <> +t:
      %Equal.sym(H.Judged, H.judge(orgs, hub, t), alone(W.judge(orgs, hub, H.replies(t))), judge_same(orgs, hub, t))
        : {H.judge.one(orgs, hub, h, _) == alone(W.judge(orgs, hub, H.reply(h) <> H.replies(t))) : H.Judged}
      one_same(orgs, hub, h, H.replies(t))

# LAW: the lock decided over the verdicts kept is the one decided over them
# all
law doc_same:
  for +nx: Up.Next
  for +listing: W.Listing
  for +rs: List<&2, W.Reply>
  {H.doc.judged(nx, listing, H.trees.judged(nx), P.lean(W.judge(W.next.origins(nx), W.next.hub(nx), rs)))
    == P.decide.lean(W.inputs.of(nx, listing, rs)) : P.Doc}

def doc_same(nx, listing, rs):
  +first = H.trees.judged(nx)
  +js = W.judge(W.next.origins(nx), W.next.hub(nx), rs)
  Equal.cong(List<&2, W.Judged>, P.Doc,
    ls => P.decide(W.Inputs{Up.next.model(nx), Up.next.stop(nx), W.listing.of(nx, listing), ls}),
    List.append(&2, W.Judged, P.lean(first), P.lean(js)), P.lean(List.append(&2, W.Judged, first, js)),
    Equal.sym(List<&2, W.Judged>, P.lean(List.append(&2, W.Judged, first, js)),
      List.append(&2, W.Judged, P.lean(first), P.lean(js)), lean_append(first, js)))

# LAW: and the plan is the same plan
law plan_same:
  for +nx: Up.Next
  for +listing: W.Listing
  for +hs: List<&2, H.Heard>
  {H.plan(nx, listing, hs) == P.plan.lean(nx, listing, H.replies(hs)) : P.Plan}

def plan_same(nx, listing, hs):
  +orgs = W.next.origins(nx)
  +hub = W.next.hub(nx)
  +rs = H.replies(hs)
  +cs = P.fetched(List.append(&2, W.Reply, H.trees(nx), rs))
  +first = H.trees.judged(nx)
  +js = W.judge(orgs, hub, rs)
  %Equal.sym(H.Judged, H.judge(orgs, hub, hs), alone(js), judge_same(orgs, hub, hs))
    : {H.plan.judged(nx, listing, cs, first, _) == P.plan.lean(nx, listing, rs) : P.Plan}
  Equal.cong(P.Doc, P.Plan, doc => P.made(nx, cs, List.append(&2, W.Judged, first, js), doc),
    H.doc.judged(nx, listing, first, P.lean(js)), P.decide.lean(W.inputs.of(nx, listing, rs)),
    doc_same(nx, listing, rs))

# ---------------------------------------------------------------------------
# the step

law names_same:
  for names: List<&2, W.Ask>
  for +nx: Up.Next
  for +listing: W.Listing
  for +hs: List<&2, H.Heard>
  {H.step.names(names, nx, listing, hs) == P.step.names(names, nx, listing, H.replies(hs)) : P.Step}

def names_same(names, nx, listing, hs):
  match names:
    case _h <> _t:
      {==}
    case []:
      Equal.cong(P.Plan, P.Step, pl => P.Run{pl}, H.plan(nx, listing, hs), P.plan.lean(nx, listing, H.replies(hs)),
        plan_same(nx, listing, hs))

law step_open_same:
  for open: P.Open
  for +nx: Up.Next
  for +listing: W.Listing
  for +hs: List<&2, H.Heard>
  {H.step.open(open, nx, listing, hs) == P.step.open(open, nx, listing, H.replies(hs)) : P.Step}

def step_open_same(open, nx, listing, hs):
  match open:
    case P.Open{pkgs, names}:
      match pkgs:
        case _h <> _t:
          {==}
        case []:
          names_same(names, nx, listing, hs)

law ups_same:
  for ups: List<&2, Up.Ask>
  for +here: String
  for +nx: Up.Next
  for +listing: W.Listing
  for +hs: List<&2, H.Heard>
  {H.step.ups(ups, here, nx, listing, hs) == P.step.ups(ups, here, nx, listing, H.replies(hs)) : P.Step}

def ups_same(ups, here, nx, listing, hs):
  match ups:
    case _h <> _t:
      {==}
    case []:
      %open_same(here, nx, listing, hs)
        : {H.step.open(H.open(here, nx, listing, hs), nx, listing, hs)
          == P.step.open(_, nx, listing, H.replies(hs)) : P.Step}
      step_open_same(H.open(here, nx, listing, hs), nx, listing, hs)

def Laws.kept_checks_step(back, hw):
  match back:
    case U.Back{+book, +spec, +fs, +lock}:
      match hw:
        case H.World{+args, +ledger, +listing, +names, sure, +hs, +ups}:
          Root.root_named(names, book, spec, fs, lock, args, ledger, listing, H.replies(hs), ups,
            Given.own(names, listing, sure))
    case U.Alone{}:
      match hw:
        case H.World{+args, +ledger, +listing, +names, sure, +hs, +ups}:
          +nx = W.next(args, ledger, ups)
          Equal.trans(P.Step, H.step.fronted(H.World{args, ledger, listing, names, sure, hs, ups}),
            H.step(H.World{args, ledger, listing, names, sure, hs, ups}),
            P.step(W.World{args, ledger, listing, H.replies(hs), ups}),
            Once.heard_step_given(H.World{args, ledger, listing, names, sure, hs, ups}),
            ups_same(Up.next.asks(nx), W.here.of(args), nx, listing, hs))

# ---------------------------------------------------------------------------
# the rounds

law of_same:
  for rp: W.Reply
  {H.reply(H.of(rp)) == rp : W.Reply}

def of_same(rp):
  match rp:
    case W.Reply{_ask, answer}:
      match answer:
        case W.Got{_how, _manifest, _ss}:
          {==}
        case W.Miss{_why}:
          {==}
        case W.Said{_text}:
          {==}
        case W.Locked{_text}:
          {==}

law all_same:
  for rs: List<&2, W.Reply>
  {H.replies(H.all(rs)) == rs : List<&2, W.Reply>}

def all_same(rs):
  match rs:
    case []:
      {==}
    case +h <> +t:
      %Equal.sym(W.Reply, H.reply(H.of(h)), h, of_same(h))
        : {_ <> H.replies(H.all(t)) == h <> t : List<&2, W.Reply>}
      Equal.cong(List<&2, W.Reply>, List<&2, W.Reply>, rest => h <> rest, H.replies(H.all(t)), t, all_same(t))

def Laws.kept_checks_start(world):
  match world:
    case W.World{+args, +ledger, +listing, +rs, +ups}:
      Equal.cong(List<&2, W.Reply>, W.World, xs => W.World{args, ledger, listing, xs, ups}, H.replies(H.all(rs)), rs,
        all_same(rs))

law replies_append:
  for xs: List<&2, H.Heard>
  for +ys: List<&2, H.Heard>
  {H.replies(List.append(&2, H.Heard, xs, ys)) == List.append(&2, W.Reply, H.replies(xs), H.replies(ys))
    : List<&2, W.Reply>}

def replies_append(xs, ys):
  match xs:
    case []:
      {==}
    case +h <> +t:
      Equal.cong(List<&2, W.Reply>, List<&2, W.Reply>, rest => H.reply(h) <> rest,
        H.replies(List.append(&2, H.Heard, t, ys)), List.append(&2, W.Reply, H.replies(t), H.replies(ys)),
        replies_append(t, ys))

def Laws.kept_checks_grow(hw, hs, us):
  match hw:
    case H.World{+args, +ledger, +listing, _names, _sure, +old, +ups}:
      Equal.cong(List<&2, W.Reply>, W.World,
        xs => W.World{args, ledger, listing, xs, List.append(&2, Up.Reply, ups, us)},
        H.replies(List.append(&2, H.Heard, old, hs)), List.append(&2, W.Reply, H.replies(old), H.replies(hs)),
        replies_append(old, hs))

# ---------------------------------------------------------------------------
# what `ez doctor` asks of them

def Laws.kept_checks_ask(hw):
  match hw:
    case H.World{+args, +ledger, +listing, _names, _sure, +hs, +ups}:
      open_same(W.here.of(args), W.next(args, ledger, ups), listing, hs)

def Laws.kept_checks_decide(hw):
  match hw:
    case H.World{+args, +ledger, +listing, _names, _sure, +hs, +ups}:
      +nx = W.next(args, ledger, ups)
      +orgs = W.next.origins(nx)
      +hub = W.next.hub(nx)
      +js = W.judge(orgs, hub, H.replies(hs))
      %Equal.sym(H.Judged, H.judge(orgs, hub, hs), alone(js), judge_same(orgs, hub, hs))
        : {H.decided.judged(nx, listing, _) == P.decide.lean(W.inputs.of(nx, listing, H.replies(hs))) : P.Doc}
      doc_same(nx, listing, H.replies(hs))
