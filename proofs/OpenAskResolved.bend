# proofs of laws/OpenAskResolved.bend
import Base
import ../src/check/eq.bend as Eq
import ../src/check/str.bend as Str
import ../src/pkg/pkg.bend as K
import ../src/pkg/path.bend as Path
import ../src/pkg/entry.bend as Ent
import ../src/ez/named.bend as Named
import ../src/hub/hub.bend as Web
import ../src/ledger/manifest.bend as M
import ../src/lock/lock.bend as L
import ../src/lock/up.bend as Up
import ../src/lock/book.bend as Book
import ../src/lock/open.bend as Open
import ../laws/OpenAskResolved.bend as Laws
import ../laws/defs/SectionsGivenOnce.bend as D1

def Laws.closed_reads_as_is(book, rs, shut):
  %Equal.sym(Bool, Open.closed(Book.asked(book)), True{}, shut)
    : {Open.next.at(_, Book.asked(book), book, rs) == Up.plain(Book.read(book)) : Up.Next}
  {==}

def Laws.pinned_not_resolved(dir, hub, dep, rs, whole):
  %Equal.sym(Bool, Book.dep.whole(dep), True{}, whole)
    : {Open.dep.at(_, rs, dir, hub, dep) == Open.Idle{} : Open.Res}
  {==}

def Laws.pinned_tool_not_resolved(dir, tool, rs, shut):
  %Equal.sym(Bool, Open.tool.open(M.tool.source(tool)), False{}, shut)
    : {Open.tool.at(_, rs, dir, tool) == Open.Kept{} : Open.Fill}
  {==}

# ---------------------------------------------------------------------------
# what an ask resolves to

# LAW: a hash the hub may give is a hash
law named_some:
  for h: String
  for ok: {L.hash.ok(h) == True{} : Bool}
  {String.is_empty(h) == False{} : Bool}

def named_some(h, ok):
  match h:
    case SNil{}:
      Eq.bit.absurd(&2, {String.is_empty("") == False{} : Bool}, ok)
    case SCon{_c, _cs}:
      {==}

# LAW: the entry picked is the one asked for, when one was
law pick_fits:
  for none: Bool
  for part: String
  for +fs: List<&2, K.Item>
  for +entry: String
  for e: {String.is_empty(entry) == none : Bool}
  {Bool.or(none, String.eq(entry, Ent.pick(none, part, fs, entry))) == True{} : Bool}

def pick_fits(none, _part, _fs, entry, _e):
  match none:
    case True{}:
      {==}
    case False{}:
      Eq.string_eq_self(entry)

# LAW: a hub record of the ask's own name, with a hash and the entry picked,
# answers it
law hub_fits:
  for +dir: String
  for +name: String
  for +entry: String
  for +nv: String
  for +hash: String
  for +fs: List<&2, K.Item>
  for given: {String.is_empty(nv) == False{} : Bool}
  for some: {String.is_empty(hash) == False{} : Bool}
  {Book.dep.answers(dir, M.Dep{name, "", entry, M.Hub{nv}},
    M.Dep{name, hash, Ent.pick(String.is_empty(entry), Named.hub.part(nv), fs, entry), M.Hub{nv}}) == True{} : Bool}

def hub_fits(_dir, _name, entry, nv, hash, fs, given, some):
  +at = Ent.pick(String.is_empty(entry), Named.hub.part(nv), fs, entry)
  %Equal.sym(Bool, String.is_empty(hash), False{}, some)
    : {Bool.and(Bool.not(_), Bool.and(Bool.or(String.is_empty(entry), String.eq(entry, at)),
        Bool.and(Bool.not(String.is_empty(nv)), String.eq(nv, nv)))) == True{} : Bool}
  %Equal.sym(Bool, Bool.or(String.is_empty(entry), String.eq(entry, at)), True{},
    pick_fits(String.is_empty(entry), Named.hub.part(nv), fs, entry, {==}))
    : {Bool.and(_, Bool.and(Bool.not(String.is_empty(nv)), String.eq(nv, nv))) == True{} : Bool}
  %Equal.sym(Bool, String.is_empty(nv), False{}, given)
    : {Bool.and(Bool.not(_), String.eq(nv, nv)) == True{} : Bool}
  Eq.string_eq_self(nv)

def Laws.hub_ask_resolved(dir, hub, name, entry, nv, rs, text, body, given, ruled, said, named, served, right, held):
  +asked : M.Dep = M.Dep{name, "", entry, M.Hub{nv}}
  +hash = String.trim(text)
  +fs = L.manifest.files(String.lines(body))
  +at = Ent.pick(String.is_empty(entry), Named.hub.part(nv), fs, entry)
  +rec : M.Dep = M.Dep{name, hash, at, M.Hub{nv}}
  +want : Open.Res = Open.Got{rec, Open.hub.says(nv, hash), []}
  +ask : Up.Ask = Up.HubHas{hub, hash}
  %Equal.sym(Bool, String.is_empty(nv), False{}, given)
    : {Open.hub.none(_, rs, dir, hub, asked, nv) == want : Open.Res}
  %Equal.sym(Bool, K.name.ok(nv), True{}, ruled) : {Open.hub.one(_, rs, dir, hub, asked, nv) == want : Open.Res}
  %Equal.sym(Up.Said, Up.text.said(rs, Up.HubName{hub, nv}), Up.Said{text}, said)
    : {Open.hub.said(_, rs, dir, hub, asked, nv) == want : Open.Res}
  %Equal.sym(Bool, L.hash.ok(hash), True{}, named) : {Open.hub.named(_, rs, dir, hub, asked, hash, nv) == want
    : Open.Res}
  %Equal.sym(Up.Heard, Up.heard(rs, ask), Up.Heard{Up.HubSaid{Web.Have{body}}}, served)
    : {Open.hub.served(_, ask, dir, asked, hash, nv) == want : Open.Res}
  %Equal.sym(Bool, String.eq(Up.hash.of(body), hash), True{}, right)
    : {Open.hub.body(_, dir, asked, hash, nv, body) == want : Open.Res}
  %Equal.sym(Bool, Bool.or(String.is_empty(entry), Ent.holds(fs, Path.norm(entry))), True{}, held)
    : {Open.hub.held(_, dir, asked, hash, nv, at) == want : Open.Res}
  %Equal.sym(Bool, Book.dep.answers(dir, asked, rec), True{},
    hub_fits(dir, name, entry, nv, hash, fs, given, named_some(hash, named)))
    : {Open.dep.fit(_, name, rec, Open.hub.says(nv, hash), []) == want : Open.Res}
  {==}

def Laws.other_manifest_refused(dir, hub, name, entry, nv, rs, text, body, given, ruled, said, named, served, wrong):
  +asked : M.Dep = M.Dep{name, "", entry, M.Hub{nv}}
  +hash = String.trim(text)
  +ask : Up.Ask = Up.HubHas{hub, hash}
  %Equal.sym(Bool, String.is_empty(nv), False{}, given)
    : {Laws.found(Open.hub.none(_, rs, dir, hub, asked, nv)) == False{} : Bool}
  %Equal.sym(Bool, K.name.ok(nv), True{}, ruled)
    : {Laws.found(Open.hub.one(_, rs, dir, hub, asked, nv)) == False{} : Bool}
  %Equal.sym(Up.Said, Up.text.said(rs, Up.HubName{hub, nv}), Up.Said{text}, said)
    : {Laws.found(Open.hub.said(_, rs, dir, hub, asked, nv)) == False{} : Bool}
  %Equal.sym(Bool, L.hash.ok(hash), True{}, named)
    : {Laws.found(Open.hub.named(_, rs, dir, hub, asked, hash, nv)) == False{} : Bool}
  %Equal.sym(Up.Heard, Up.heard(rs, ask), Up.Heard{Up.HubSaid{Web.Have{body}}}, served)
    : {Laws.found(Open.hub.served(_, ask, dir, asked, hash, nv)) == False{} : Bool}
  %Equal.sym(Bool, String.eq(Up.hash.of(body), hash), False{}, wrong)
    : {Laws.found(Open.hub.body(_, dir, asked, hash, nv, body)) == False{} : Bool}
  {==}

def Laws.git_ask_resolved(
  dir,
  _hub,
  name,
  entry,
  url,
  rev,
  tag,
  root,
  nar,
  vend,
  rs,
  to,
  tt,
  br,
  tnar,
  fs,
  at,
  hash,
  troot,
  files,
  sums,
  used,
  as,
  given,
  tip,
  tree,
  there,
  walk,
  srcs,
  named,
  fits
):
  +asked : M.Dep = M.Dep{name, "", entry, M.Git{url, rev, tag, root, nar, vend}}
  +from = Path.anchor(dir, url)
  +own = Laws.entry.of(entry, fs)
  +rec : M.Dep = M.Dep{name, as, own, M.Git{from, to, tag, troot, tnar, False{}}}
  +says = Open.dep.says(asked, as, to)
  +laid : List<&2, Up.Laid> = [Up.Laid{as, tnar, K.manifest_of(sums), K.texts(K.files_of(sums), files)}]
  +want : Open.Res = Open.Got{rec, says, laid}
  +ask : Up.Ask = Up.Clone{from, to}
  +at_tree : Open.Tree = Open.Tree{from, to, own, tnar}
  %Equal.sym(Bool, String.is_empty(Laws.ref(rev, tag)), False{}, given)
    : {Open.git.one(_, rs, dir, asked, from, Laws.ref(rev, tag)) == want : Open.Res}
  %Equal.sym(Up.Tip, Up.follow(rs, from, Laws.ref(rev, tag)), Up.At{to, tt, br}, tip)
    : {Open.git.tip(_, rs, dir, asked, from) == want : Open.Res}
  %Equal.sym(Up.Heard, Up.heard(rs, ask), Up.Heard{Up.Cloned{tnar, fs}}, tree)
    : {Open.git.tree(_, ask, rs, dir, asked, from, to) == want : Open.Res}
  %Equal.sym(Maybe<&2, String>, K.look(fs, Path.norm(own)), Some{at}, there)
    : {Open.git.entry(_, rs, dir, asked, at_tree, fs) == want : Open.Res}
  %Equal.sym(K.Walked, K.of.fuel(K.walk.fuel(fs), Path.norm(own), fs), K.Walked{hash, troot, files, sums}, walk)
    : {Open.git.walked(_, rs, dir, asked, at_tree) == want : Open.Res}
  %Equal.sym(Up.Srcs, Up.sources(rs, Up.Committed{}), Up.Srcs{used}, srcs)
    : {Open.git.known(_, dir, asked, at_tree, hash, troot, files, sums) == want : Open.Res}
  %Equal.sym(String, Open.git.name(hash, K.files_of(sums), Open.imported(used)), as, named)
    : {Open.dep.fit(Book.dep.answers(dir, asked, M.Dep{name, _, own, M.Git{from, to, tag, troot, tnar, False{}}}), name,
        M.Dep{name, _, own, M.Git{from, to, tag, troot, tnar, False{}}}, Open.dep.says(asked, _, to),
        [Up.Laid{_, tnar, K.manifest_of(sums), K.texts(K.files_of(sums), files)}]) == want : Open.Res}
  %Equal.sym(Bool, Book.dep.answers(dir, asked, rec), True{}, fits)
    : {Open.dep.fit(_, name, rec, says, laid) == want : Open.Res}
  {==}

def Laws.tool_ask_resolved(
  dir,
  name,
  entry,
  bin,
  url,
  rev,
  tag,
  root,
  nar,
  vend,
  rs,
  to,
  tt,
  br,
  tnar,
  open,
  tip,
  weighed,
  fits
):
  +src : M.Source = M.Git{url, rev, tag, root, nar, vend}
  +tool : M.Cli = M.Cli{name, entry, bin, src}
  +from = Path.anchor(dir, url)
  +pin : M.Source = M.Git{from, to, tag, M.root.or(root), tnar, False{}}
  +says = Open.tool.says(tool, to)
  +want : Open.Fill = Open.Filled{pin, says}
  %Equal.sym(Bool, Open.tool.open(src), True{}, open) : {Open.tool.at(_, rs, dir, tool) == want : Open.Fill}
  %Equal.sym(Up.Tip, Up.follow(rs, from, Laws.ref(rev, tag)), Up.At{to, tt, br}, tip)
    : {Open.tool.tip(_, rs, dir, tool, from) == want : Open.Fill}
  %Equal.sym(Up.Wd, Up.weighed(rs, Up.Weigh{from, to}), Up.Wd{tnar}, weighed)
    : {Open.tool.weighed(_, dir, tool, from, to) == want : Open.Fill}
  %Equal.sym(Bool, Book.tool.reads(dir, src, pin), True{}, fits) : {Open.tool.fit(_, name, pin, says) == want
    : Open.Fill}
  {==}

# ---------------------------------------------------------------------------
# what is found answers the ask: every way to a record ends in `dep.fit`, or
# `tool.fit` for a tool, which takes only one that does

# whether what was found for an ask, if anything was, answers it
def ans(+dir: String, +dep: M.Dep, res: Open.Res) -> Bool:
  match res:
    case Open.Got{rec, _says, _trees}:
      Book.dep.answers(dir, dep, rec)
    case Open.Idle{}:
      True{}
    case Open.Want{_ask}:
      True{}
    case Open.No{_why}:
      True{}

# LAW: so at this step
law ans_fit:
  for b: Bool
  for +dir: String
  for +dep: M.Dep
  for +name: String
  for +rec: M.Dep
  for says: List<&2, String>
  for trees: List<&2, Up.Laid>
  for e: {Book.dep.answers(dir, dep, rec) == b : Bool}
  {ans(dir, dep, Open.dep.fit(b, name, rec, says, trees)) == True{} : Bool}

def ans_fit(b, _dir, _dep, _name, _rec, _says, _trees, e):
  match b:
    case True{}:
      e
    case False{}:
      {==}

# LAW: so at this step
law ans_held:
  for b: Bool
  for +dir: String
  for +dep: M.Dep
  for +hash: String
  for +nv: String
  for +entry: String
  {ans(dir, dep, Open.hub.held(b, dir, dep, hash, nv, entry)) == True{} : Bool}

def ans_held(b, dir, dep, hash, nv, entry):
  match b:
    case True{}:
      +rec : M.Dep = M.Dep{M.dep.name(dep), hash, entry, M.Hub{nv}}
      ans_fit(Book.dep.answers(dir, dep, rec), dir, dep, M.dep.name(dep), rec, Open.hub.says(nv, hash), [], {==})
    case False{}:
      {==}

# LAW: so at this step
law ans_body:
  for b: Bool
  for +dir: String
  for +dep: M.Dep
  for +hash: String
  for +nv: String
  for +body: String
  {ans(dir, dep, Open.hub.body(b, dir, dep, hash, nv, body)) == True{} : Bool}

def ans_body(b, dir, dep, hash, nv, body):
  match b:
    case True{}:
      +fs = L.manifest.files(String.lines(body))
      +own = M.dep.entry(dep)
      ans_held(Bool.or(String.is_empty(own), Ent.holds(fs, Path.norm(own))), dir, dep, hash, nv,
        Ent.pick(String.is_empty(own), Named.hub.part(nv), fs, own))
    case False{}:
      {==}

# LAW: so at this step
law ans_served:
  for got: Up.Heard
  for ask: Up.Ask
  for +dir: String
  for +dep: M.Dep
  for +hash: String
  for +nv: String
  {ans(dir, dep, Open.hub.served(got, ask, dir, dep, hash, nv)) == True{} : Bool}

def ans_served(got, _ask, dir, dep, hash, nv):
  match got:
    case Up.Open{}:
      {==}
    case Up.Heard{answer}:
      match answer:
        case Up.HubSaid{Web.Have{+body}}:
          ans_body(String.eq(Up.hash.of(body), hash), dir, dep, hash, nv, body)
        case Up.HubSaid{Web.Miss{_why}}:
          {==}
        case Up.Miss{_why}:
          {==}
        case Up.Printed{_ok, _text}:
          {==}
        case Up.Onward{_yes}:
          {==}
        case Up.Checkout{_nar, _root, _manifest, _srcs}:
          {==}
        case Up.Weighed{_nar}:
          {==}
        case Up.Plain{_text}:
          {==}
        case Up.Files{_files}:
          {==}
        case Up.Cloned{_nar, _files}:
          {==}

# LAW: so at this step
law ans_named:
  for b: Bool
  for +rs: List<&2, Up.Reply>
  for +dir: String
  for +hub: String
  for +dep: M.Dep
  for +hash: String
  for +nv: String
  {ans(dir, dep, Open.hub.named(b, rs, dir, hub, dep, hash, nv)) == True{} : Bool}

def ans_named(b, rs, dir, hub, dep, hash, nv):
  match b:
    case True{}:
      +ask : Up.Ask = Up.HubHas{hub, hash}
      ans_served(Up.heard(rs, ask), ask, dir, dep, hash, nv)
    case False{}:
      {==}

# LAW: so at this step
law ans_said:
  for said: Up.Said
  for +rs: List<&2, Up.Reply>
  for +dir: String
  for +hub: String
  for +dep: M.Dep
  for +nv: String
  {ans(dir, dep, Open.hub.said(said, rs, dir, hub, dep, nv)) == True{} : Bool}

def ans_said(said, rs, dir, hub, dep, nv):
  match said:
    case Up.Said{+text}:
      ans_named(L.hash.ok(String.trim(text)), rs, dir, hub, dep, String.trim(text), nv)
    case Up.Unsaid{_why}:
      {==}
    case Up.Unasked{_ask}:
      {==}

# LAW: so at this step
law ans_one:
  for ruled: Bool
  for +rs: List<&2, Up.Reply>
  for +dir: String
  for +hub: String
  for +dep: M.Dep
  for +nv: String
  {ans(dir, dep, Open.hub.one(ruled, rs, dir, hub, dep, nv)) == True{} : Bool}

def ans_one(ruled, rs, dir, hub, dep, nv):
  match ruled:
    case True{}:
      ans_said(Up.text.said(rs, Up.HubName{hub, nv}), rs, dir, hub, dep, nv)
    case False{}:
      {==}

# LAW: so at this step
law ans_hub:
  for none: Bool
  for +rs: List<&2, Up.Reply>
  for +dir: String
  for +hub: String
  for +dep: M.Dep
  for +nv: String
  {ans(dir, dep, Open.hub.none(none, rs, dir, hub, dep, nv)) == True{} : Bool}

def ans_hub(none, rs, dir, hub, dep, nv):
  match none:
    case True{}:
      {==}
    case False{}:
      ans_one(K.name.ok(nv), rs, dir, hub, dep, nv)

# LAW: so at this step
law ans_known:
  for srcs: Up.Srcs
  for +dir: String
  for +dep: M.Dep
  for +tree: Open.Tree
  for +hash: String
  for +root: String
  for fs: List<&2, K.Source>
  for +sums: List<&2, K.Item>
  {ans(dir, dep, Open.git.known(srcs, dir, dep, tree, hash, root, fs, sums)) == True{} : Bool}

def ans_known(srcs, dir, dep, tree, hash, root, fs, sums):
  match srcs:
    case Up.Srcs{found}:
      Open.Tree{+url, +rev, +entry, +nar} = tree
      +name = Open.git.name(hash, K.files_of(sums), Open.imported(found))
      +src = M.source.dep(dep)
      +rec : M.Dep = M.Dep{M.dep.name(dep), name, entry, M.Git{url, rev, M.source.tag(src), root, nar, False{}}}
      ans_fit(Book.dep.answers(dir, dep, rec), dir, dep, M.dep.name(dep), rec,
        Open.dep.says(dep, name, rev),
        [Up.Laid{name, nar, K.manifest_of(sums), K.texts(K.files_of(sums), fs)}], {==})
    case Up.SrcsWait{_ask}:
      {==}
    case Up.SrcsNo{_why}:
      {==}

# LAW: so at this step
law ans_walked:
  for got: K.Walked
  for +rs: List<&2, Up.Reply>
  for +dir: String
  for +dep: M.Dep
  for +tree: Open.Tree
  {ans(dir, dep, Open.git.walked(got, rs, dir, dep, tree)) == True{} : Bool}

def ans_walked(got, rs, dir, dep, tree):
  match got:
    case K.Walked{+hash, +root, fs, +sums}:
      ans_known(Up.sources(rs, Up.Committed{}), dir, dep, tree, hash, root, fs, sums)
    case K.Asks{_at}:
      {==}
    case K.Refused{_why}:
      {==}

# LAW: so at this step
law ans_entry:
  for got: Maybe<&2, String>
  for +rs: List<&2, Up.Reply>
  for +dir: String
  for +dep: M.Dep
  for +tree: Open.Tree
  for +fs: List<&2, K.Source>
  {ans(dir, dep, Open.git.entry(got, rs, dir, dep, tree, fs)) == True{} : Bool}

def ans_entry(got, rs, dir, dep, tree, fs):
  match got:
    case Some{_text}:
      ans_walked(K.of.fuel(K.walk.fuel(fs), Path.norm(Open.tree.entry(tree)), fs), rs, dir, dep, tree)
    case None{}:
      Open.Tree{_url, _rev, _entry, _nar} = tree
      {==}

# LAW: so at this step
law ans_tree:
  for got: Up.Heard
  for ask: Up.Ask
  for +rs: List<&2, Up.Reply>
  for +dir: String
  for +dep: M.Dep
  for +url: String
  for +rev: String
  {ans(dir, dep, Open.git.tree(got, ask, rs, dir, dep, url, rev)) == True{} : Bool}

def ans_tree(got, _ask, rs, dir, dep, url, rev):
  match got:
    case Up.Open{}:
      {==}
    case Up.Heard{answer}:
      match answer:
        case Up.Cloned{+nar, +fs}:
          +entry = Laws.entry.of(M.dep.entry(dep), fs)
          ans_entry(K.look(fs, Path.norm(entry)), rs, dir, dep, Open.Tree{url, rev, entry, nar}, fs)
        case Up.Miss{_why}:
          {==}
        case Up.Printed{_ok, _text}:
          {==}
        case Up.Onward{_yes}:
          {==}
        case Up.Checkout{_nar, _root, _manifest, _srcs}:
          {==}
        case Up.Weighed{_nar}:
          {==}
        case Up.HubSaid{_got}:
          {==}
        case Up.Plain{_text}:
          {==}
        case Up.Files{_files}:
          {==}

# LAW: so at this step
law ans_tip:
  for tip: Up.Tip
  for +rs: List<&2, Up.Reply>
  for +dir: String
  for +dep: M.Dep
  for +url: String
  {ans(dir, dep, Open.git.tip(tip, rs, dir, dep, url)) == True{} : Bool}

def ans_tip(tip, rs, dir, dep, url):
  match tip:
    case Up.At{+rev, _tag, _branch}:
      +ask : Up.Ask = Up.Clone{url, rev}
      ans_tree(Up.heard(rs, ask), ask, rs, dir, dep, url, rev)
    case Up.TipWait{_ask}:
      {==}
    case Up.TipNo{_why}:
      {==}

# LAW: so at this step
law ans_git:
  for none: Bool
  for +rs: List<&2, Up.Reply>
  for +dir: String
  for +dep: M.Dep
  for +url: String
  for +ref: String
  {ans(dir, dep, Open.git.one(none, rs, dir, dep, url, ref)) == True{} : Bool}

def ans_git(none, rs, dir, dep, url, ref):
  match none:
    case True{}:
      {==}
    case False{}:
      ans_tip(Up.follow(rs, url, ref), rs, dir, dep, url)

# LAW: so at this step
law ans_src:
  for src: M.Source
  for +rs: List<&2, Up.Reply>
  for +dir: String
  for +hub: String
  for +dep: M.Dep
  {ans(dir, dep, Open.dep.src(src, rs, dir, hub, dep)) == True{} : Bool}

def ans_src(src, rs, dir, hub, dep):
  match src:
    case M.Hub{+nv}:
      ans_hub(String.is_empty(nv), rs, dir, hub, dep, nv)
    case M.Git{+url, +rev, +tag, _root, _nar, _vend}:
      +want = Laws.ref(rev, tag)
      ans_git(String.is_empty(want), rs, dir, dep, Path.anchor(dir, url), want)
    case M.Member{_path, _nv}:
      {==}

# LAW: so at this step
law ans_at:
  for whole: Bool
  for +rs: List<&2, Up.Reply>
  for +dir: String
  for +hub: String
  for +dep: M.Dep
  {ans(dir, dep, Open.dep.at(whole, rs, dir, hub, dep)) == True{} : Bool}

def ans_at(whole, rs, dir, hub, dep):
  match whole:
    case True{}:
      {==}
    case False{}:
      ans_src(M.source.dep(dep), rs, dir, hub, dep)

def Laws.found_answers(dir, hub, dep, rs, _rec, _says, _trees, got):
  %got : {ans(dir, dep, _) == True{} : Bool}
  ans_at(Book.dep.whole(dep), rs, dir, hub, dep)

# the same for a tool
def fits(+dir: String, src: M.Source, got: Open.Fill) -> Bool:
  match got:
    case Open.Filled{pin, _says}:
      Book.tool.reads(dir, src, pin)
    case Open.Kept{}:
      True{}
    case Open.FillWant{_ask}:
      True{}
    case Open.FillNo{_why}:
      True{}

# LAW: so at this step
law fits_fit:
  for b: Bool
  for +dir: String
  for +src: M.Source
  for +name: String
  for +pin: M.Source
  for says: List<&2, String>
  for e: {Book.tool.reads(dir, src, pin) == b : Bool}
  {fits(dir, src, Open.tool.fit(b, name, pin, says)) == True{} : Bool}

def fits_fit(b, _dir, _src, _name, _pin, _says, e):
  match b:
    case True{}:
      e
    case False{}:
      {==}

# LAW: so at this step
law fits_weighed:
  for wd: Up.Wd
  for +dir: String
  for +tool: M.Cli
  for +url: String
  for +rev: String
  {fits(dir, M.tool.source(tool), Open.tool.weighed(wd, dir, tool, url, rev)) == True{} : Bool}

def fits_weighed(wd, dir, tool, url, rev):
  match wd:
    case Up.Wd{+nar}:
      +src = M.tool.source(tool)
      +pin : M.Source = M.Git{url, rev, M.source.tag(src), M.root.or(M.source.root(src)), nar, False{}}
      fits_fit(Book.tool.reads(dir, src, pin), dir, src, M.tool.name(tool), pin,
        Open.tool.says(tool, rev), {==})
    case Up.WdWait{_ask}:
      {==}
    case Up.WdNo{_why}:
      {==}

# LAW: so at this step
law fits_tip:
  for tip: Up.Tip
  for +rs: List<&2, Up.Reply>
  for +dir: String
  for +tool: M.Cli
  for +url: String
  {fits(dir, M.tool.source(tool), Open.tool.tip(tip, rs, dir, tool, url)) == True{} : Bool}

def fits_tip(tip, rs, dir, tool, url):
  match tip:
    case Up.At{+rev, _tag, _branch}:
      fits_weighed(Up.weighed(rs, Up.Weigh{url, rev}), dir, tool, url, rev)
    case Up.TipWait{_ask}:
      {==}
    case Up.TipNo{_why}:
      {==}

# LAW: so at this step
law fits_at:
  for open: Bool
  for +rs: List<&2, Up.Reply>
  for +dir: String
  for +tool: M.Cli
  {fits(dir, M.tool.source(tool), Open.tool.at(open, rs, dir, tool)) == True{} : Bool}

def fits_at(open, rs, dir, tool):
  match open:
    case False{}:
      {==}
    case True{}:
      +src = M.tool.source(tool)
      +url = Path.anchor(dir, M.source.url(src))
      fits_tip(Up.follow(rs, url, Open.ref(src)), rs, dir, tool, url)

def Laws.found_tool_reads(dir, tool, rs, _pin, _says, got):
  %got : {fits(dir, M.tool.source(tool), _) == True{} : Bool}
  fits_at(Open.tool.open(M.tool.source(tool)), rs, dir, tool)

# ---------------------------------------------------------------------------
# the ledger a lock that goes on is made from

# LAW: a refusal gives a reason
law halt_said:
  for why: String
  {String.is_empty(Up.halt.why(why)) == False{} : Bool}

def halt_said(why):
  match why:
    case SNil{}:
      {==}
    case SCon{_c, _cs}:
      {==}

# LAW: a ledger with nothing open reads as its asks with their pins
law shut_reads.at:
  for +dir: String
  for asks: M.Read
  for pn: L.Pins
  for shut: {Open.closed(Book.filled(dir, asks, pn)) == True{} : Bool}
  {Book.pinned(dir, asks, pn) == Book.filled(dir, asks, pn) : M.Read}

def shut_reads.at(dir, asks, pn, shut):
  match asks:
    case M.Bad{_why}:
      {==}
    case M.Good{M.Manifest{name, entry, bin, hub, pubas, pubver, ds, ts}}:
      match pn:
        case L.Pins{+rds, +rts}:
          +fd = Book.deps.fill(dir, ds, rds)
          +ft = Book.tools.fill(dir, ts, rts)
          +mm : M.Manifest = M.Manifest{name, entry, bin, hub, pubas, pubver, fd, ft}
          %Equal.sym(Bool, String.is_empty(Book.open(fd)), True{},
            Eq.and.left(String.is_empty(Book.open(fd)), Open.tools.closed(ft), shut))
            : {Book.settle.go(_, Book.open(fd), mm) == M.Good{mm} : M.Read}
          {==}

# LAW: so of a book
law shut_reads:
  for book: Book.Book
  for shut: {Open.closed(Book.asked(book)) == True{} : Bool}
  {Book.read(book) == Book.asked(book) : M.Read}

def shut_reads(book, shut):
  match book:
    case Book.Book{text, +dir, pn}:
      shut_reads.at(dir, M.parse(text), pn, shut)

# a decision that goes on is made from a ledger with nothing open, which is
# this one
def Goes(+nx: Up.Next, +led: M.Read) -> Data:
  +Sigma<{Up.next.model(nx) == led : M.Read}, _ => {Open.closed(led) == True{} : Bool}>

# LAW: so at this step
law ready_goes:
  for shut: Bool
  for +full: Book.Book
  for says: List<&2, String>
  for trees: List<&2, Up.Laid>
  for +es: {Open.closed(Book.asked(full)) == shut : Bool}
  for go: {String.is_empty(Up.next.stop(Open.ready(shut, Book.read(full), says, trees))) == True{} : Bool}
  Goes(Open.ready(shut, Book.read(full), says, trees), Book.asked(full))

def ready_goes(shut, full, says, trees, es, go):
  match shut:
    case True{}:
      (shut_reads(full, es), es)
    case False{}:
      Eq.bit.absurd(&2, Goes(Open.ready(False{}, Book.read(full), says, trees), Book.asked(full)), go)

# LAW: so at this step
law waits_goes:
  for asks: List<&2, Up.Ask>
  for +book: Book.Book
  for +ds: List<&2, M.Dep>
  for +ts: List<&2, M.Cli>
  for says: List<&2, String>
  for trees: List<&2, Up.Laid>
  for go: {String.is_empty(Up.next.stop(Open.waits(asks, book, ds, ts, says, trees))) == True{} : Bool}
  Goes(Open.waits(asks, book, ds, ts, says, trees), Book.asked(Open.with(book, ds, ts)))

def waits_goes(asks, book, ds, ts, says, trees, go):
  match asks:
    case []:
      +full = Open.with(book, ds, ts)
      ready_goes(Open.closed(Book.asked(full)), full, says, trees, {==}, go)
    case +hd <> +tl:
      Eq.bit.absurd(&2, Goes(Open.waits(hd <> tl, book, ds, ts, says, trees), Book.asked(Open.with(book, ds, ts))), go)

# LAW: so at this step
law settled_goes:
  for none: Bool
  for +bad: String
  for found: Open.Found
  for +book: Book.Book
  for go: {String.is_empty(Up.next.stop(Open.settled(none, bad, found, book))) == True{} : Bool}
  Goes(Open.settled(none, bad, found, book),
    Book.asked(Open.with(book, Open.found.deps(found), Open.found.tools(found))))

def settled_goes(none, bad, found, book, go):
  match none:
    case True{}:
      match found:
        case Open.Found{+ds, +ts, says, trees, asks, _why}:
          waits_goes(asks, book, ds, ts, says, trees, go)
    case False{}:
      Eq.bit.absurd(&2, Goes(Up.stopped(Book.read(book), bad, []),
          Book.asked(Open.with(book, Open.found.deps(found), Open.found.tools(found)))),
        Equal.trans(Bool, False{}, String.is_empty(Up.halt.why(bad)), True{},
          Equal.sym(Bool, String.is_empty(Up.halt.why(bad)), False{}, halt_said(bad)), go))

# ez.toml with the pins the lock holds behind the ones that were found
def full(+book: Book.Book, +rs: List<&2, Up.Reply>) -> Book.Book:
  +found = Open.found.of(Book.asked(book), Book.dir(book), rs)
  Open.with(book, Open.found.deps(found), Open.found.tools(found))

# LAW: so at this step
law resolve_goes:
  for asks: M.Read
  for +book: Book.Book
  for +rs: List<&2, Up.Reply>
  for open: {Open.closed(asks) == False{} : Bool}
  for go: {String.is_empty(Up.next.stop(Open.resolve(asks, book, rs))) == True{} : Bool}
  Goes(Open.resolve(asks, book, rs), Book.asked(Open.with(book,
    Open.found.deps(Open.found.of(asks, Book.dir(book), rs)), Open.found.tools(Open.found.of(asks, Book.dir(book),
      rs)))))

def resolve_goes(asks, book, rs, open, go):
  match asks:
    case M.Bad{+why}:
      Eq.bit.absurd2(&2, Goes(Open.resolve(M.Bad{why}, book, rs), Book.asked(Open.with(book, [], []))), open)
    case M.Good{M.Manifest{_n, _e, _b, +hub, _pa, _pv, ds, ts}}:
      +found = Open.deps.walk(ds, Book.dir(book), M.hub.or(hub), rs, Open.tools.walk(ts, Book.dir(book), rs))
      settled_goes(String.is_empty(Open.found.bad(found)), Open.found.bad(found), found, book, go)

# LAW: a lock with something open that goes on is made from ez.toml with what
# was found
law open_goes:
  for +book: Book.Book
  for +rs: List<&2, Up.Reply>
  for +open: {Open.closed(Book.asked(book)) == False{} : Bool}
  for +go: {String.is_empty(Up.next.stop(Open.next(book, rs))) == True{} : Bool}
  Goes(Open.next(book, rs), Book.asked(full(book, rs)))

def open_goes(book, rs, open, go):
  +asks = Book.asked(book)
  +same = Equal.cong(Bool, Up.Next, b => Open.next.at(b, asks, book, rs), Open.closed(asks), False{}, open)
  %Equal.sym(Up.Next, Open.next(book, rs), Open.resolve(asks, book, rs), same) : Goes(_,
    Book.asked(full(book, rs)))
  resolve_goes(asks, book, rs, open,
    Equal.trans(Bool, String.is_empty(Up.next.stop(Open.resolve(asks, book, rs))),
      String.is_empty(Up.next.stop(Open.next(book, rs))), True{},
      Equal.cong(Up.Next, Bool, nx => String.is_empty(Up.next.stop(nx)), Open.resolve(asks, book, rs),
        Open.next(book, rs), Equal.sym(Up.Next, Open.next(book, rs), Open.resolve(asks, book, rs), same)), go))

# the ledger it is made from
def goes.made(+nx: Up.Next, +led: M.Read, goes: Goes(nx, led)) -> {Up.next.model(nx) == led : M.Read}:
  (made, _none) = goes
  made

# and that nothing in it is open
def goes.none(+nx: Up.Next, +led: M.Read, goes: Goes(nx, led)) -> {Open.closed(led) == True{} : Bool}:
  (_made, none) = goes
  none

# LAW: a lock with nothing open is made from ez.toml with its pins
law shut_goes:
  for +book: Book.Book
  for +rs: List<&2, Up.Reply>
  for +shut: {Open.closed(Book.asked(book)) == True{} : Bool}
  {Up.next.model(Open.next(book, rs)) == Book.asked(book) : M.Read}

def shut_goes(book, rs, shut):
  Equal.trans(M.Read, Up.next.model(Open.next(book, rs)), Book.read(book), Book.asked(book),
    Equal.cong(Up.Next, M.Read, nx => Up.next.model(nx), Open.next(book, rs), Up.plain(Book.read(book)),
      Laws.closed_reads_as_is(book, rs, shut)), shut_reads(book, shut))

# LAW: so either way nothing is open
law none_open:
  for shut: Bool
  for +book: Book.Book
  for +rs: List<&2, Up.Reply>
  for +es: {Open.closed(Book.asked(book)) == shut : Bool}
  for +go: {String.is_empty(Up.next.stop(Open.next(book, rs))) == True{} : Bool}
  {Open.closed(Up.next.model(Open.next(book, rs))) == True{} : Bool}

def none_open(shut, book, rs, es, go):
  match shut:
    case True{}:
      Equal.trans(Bool, Open.closed(Up.next.model(Open.next(book, rs))), Open.closed(Book.asked(book)), True{},
        Equal.cong(M.Read, Bool, r => Open.closed(r), Up.next.model(Open.next(book, rs)), Book.asked(book),
          shut_goes(book, rs, es)), es)
    case False{}:
      +made = goes.made(Open.next(book, rs), Book.asked(full(book, rs)), open_goes(book, rs, es, go))
      +none = goes.none(Open.next(book, rs), Book.asked(full(book, rs)), open_goes(book, rs, es, go))
      Equal.trans(Bool, Open.closed(Up.next.model(Open.next(book, rs))), Open.closed(Book.asked(full(book, rs))),
          True{},
        Equal.cong(M.Read, Bool, r => Open.closed(r), Up.next.model(Open.next(book, rs)),
          Book.asked(full(book, rs)),
          made), none)

def Laws.resolved_leaves_none_open(book, rs, go):
  none_open(Open.closed(Book.asked(book)), book, rs, {==}, go)

# ---------------------------------------------------------------------------
# a dependency by its name: its ask is the section's, its pin the first record
# of its name, and a walk's records come first

# LAW: a record filed under a name is the section's
law put_got:
  for +rec: M.Dep
  for +says: List<&2, String>
  for +trees: List<&2, Up.Laid>
  for +name: String
  for rest: Open.Found
  {Open.found.deps(Open.dep.put(Open.Got{rec, says, trees}, name, rest)) == Open.named(rec,
    name) <> Open.found.deps(rest)
    : List<&2, M.Dep>}

def put_got(_rec, _says, _trees, _name, rest):
  match rest:
    case Open.Found{_ds, _ts, _says2, _trees2, _asks, _bad}:
      {==}

# LAW: a record under another name is not the one found
law find_passes:
  for rec: M.Dep
  for +nn: String
  for +ds: List<&2, M.Dep>
  for +name: String
  for ne: {String.eq(nn, name) == False{} : Bool}
  {M.find(Open.named(rec, nn) <> ds, name) == M.find(ds, name) : M.Dep}

def find_passes(rec, nn, ds, name, ne):
  match rec:
    case M.Dep{_n, +hash, +entry, +src}:
      %Equal.sym(Bool, String.eq(nn, name), False{}, ne)
        : {M.find.pick(_, M.Dep{nn, hash, entry, src}, M.find(ds, name)) == M.find(ds, name) : M.Dep}
      {==}

# LAW: and one under this name is
law find_takes:
  for rec: M.Dep
  for +name: String
  for +ds: List<&2, M.Dep>
  {M.find(Open.named(rec, name) <> ds, name) == Open.named(rec, name) : M.Dep}

def find_takes(rec, name, ds):
  match rec:
    case M.Dep{_n, +hash, +entry, +src}:
      %Equal.sym(Bool, String.eq(name, name), True{}, Eq.string_eq_self(name))
        : {M.find.pick(_, M.Dep{name, hash, entry, src}, M.find(ds, name)) == M.Dep{name, hash, entry, src} : M.Dep}
      {==}

# LAW: what was found for a section of another name does not change what is
# found for this one
law put_passes:
  for res: Open.Res
  for +nn: String
  for rest: Open.Found
  for +rds: List<&2, M.Dep>
  for +name: String
  for ne: {String.eq(nn, name) == False{} : Bool}
  {M.find(List.append(&2, M.Dep, Open.found.deps(Open.dep.put(res, nn, rest)), rds), name)
    == M.find(List.append(&2, M.Dep, Open.found.deps(rest), rds), name) : M.Dep}

def put_passes(res, nn, rest, rds, name, ne):
  match res rest:
    case Open.Idle{} _:
      {==}
    case Open.Got{rec, _s, _t} Open.Found{+ds, _ts, _says, _trees, _asks, _bad}:
      find_passes(rec, nn, List.append(&2, M.Dep, ds, rds), name, ne)
    case Open.Want{_a} Open.Found{_ds, _ts, _says, _trees, _asks, _bad}:
      {==}
    case Open.No{_w} Open.Found{_ds, _ts, _says, _trees, _asks, _bad}:
      {==}

# LAW: the walk's record for the section of a name is the first of that name
law walk_got.hit:
  for hit: Bool
  for +hd: M.Dep
  for +rest: Open.Found
  for +later: M.Dep
  for +dir: String
  for +hub: String
  for +rs: List<&2, Up.Reply>
  for +rds: List<&2, M.Dep>
  for +name: String
  for +rec: M.Dep
  for +says: List<&2, String>
  for +trees: List<&2, Up.Laid>
  for +eh: {String.eq(M.dep.name(hd), name) == hit : Bool}
  for got: {Open.dep.one(dir, hub, M.find.pick(hit, hd, later), rs) == Open.Got{rec, says, trees} : Open.Res}
  for ih: @e:{Open.dep.one(dir, hub, later, rs) == Open.Got{rec, says, trees} : Open.Res}
    -> {M.find(List.append(&2, M.Dep, Open.found.deps(rest), rds), name) == Open.named(rec, name) : M.Dep}
  {M.find(List.append(&2, M.Dep, Open.found.deps(Open.dep.put(Open.dep.one(dir, hub, hd, rs), M.dep.name(hd), rest)),
    rds),
      name)
    == Open.named(rec, name) : M.Dep}

def walk_got.hit(hit, hd, rest, _later, dir, hub, rs, rds, name, rec, says, trees, eh, got, ih):
  match hit:
    case True{}:
      %Equal.sym(Open.Res, Open.dep.one(dir, hub, hd, rs), Open.Got{rec, says, trees}, got)
        : {M.find(List.append(&2, M.Dep, Open.found.deps(Open.dep.put(_, M.dep.name(hd), rest)), rds), name)
          == Open.named(rec, name) : M.Dep}
      %Equal.sym(String, M.dep.name(hd), name, Str.string_eq_true(M.dep.name(hd), name, eh))
        : {M.find(List.append(&2, M.Dep, Open.found.deps(Open.dep.put(Open.Got{rec, says, trees}, _, rest)), rds), name)
          == Open.named(rec, name) : M.Dep}
      %Equal.sym(List<&2, M.Dep>, Open.found.deps(Open.dep.put(Open.Got{rec, says, trees}, name, rest)),
        Open.named(rec, name) <> Open.found.deps(rest), put_got(rec, says, trees, name, rest))
        : {M.find(List.append(&2, M.Dep, _, rds), name) == Open.named(rec, name) : M.Dep}
      find_takes(rec, name, List.append(&2, M.Dep, Open.found.deps(rest), rds))
    case False{}:
      Equal.trans(M.Dep,
        M.find(List.append(&2, M.Dep,
          Open.found.deps(Open.dep.put(Open.dep.one(dir, hub, hd, rs), M.dep.name(hd), rest)), rds),
          name),
        M.find(List.append(&2, M.Dep, Open.found.deps(rest), rds), name), Open.named(rec, name),
        put_passes(Open.dep.one(dir, hub, hd, rs), M.dep.name(hd), rest, rds, name, eh), ih(got))

# LAW: so of a whole ledger
law walk_got:
  for ds: List<&2, M.Dep>
  for +dir: String
  for +hub: String
  for +rs: List<&2, Up.Reply>
  for +base: Open.Found
  for +rds: List<&2, M.Dep>
  for +name: String
  for +rec: M.Dep
  for +says: List<&2, String>
  for +trees: List<&2, Up.Laid>
  for got: {Open.dep.one(dir, hub, M.find(ds, name), rs) == Open.Got{rec, says, trees} : Open.Res}
  {M.find(List.append(&2, M.Dep, Open.found.deps(Open.deps.walk(ds, dir, hub, rs, base)), rds),
    name) == Open.named(rec, name)
    : M.Dep}

def walk_got(ds, dir, hub, rs, base, rds, name, rec, says, trees, got):
  match ds:
    case []:
      Eq.bit.absurd(&2,
        {M.find(List.append(&2, M.Dep, Open.found.deps(base), rds), name) == Open.named(rec, name) : M.Dep},
        Equal.cong(Open.Res, Bool, r => Laws.found(r), Open.dep.one(dir, hub, M.find([], name), rs),
          Open.Got{rec, says, trees}, got))
    case M.Dep{+nn, +hh, +ee, +ss} <> +tl:
      walk_got.hit(String.eq(nn, name), M.Dep{nn, hh, ee, ss}, Open.deps.walk(tl, dir, hub, rs, base), M.find(tl, name),
        dir, hub, rs, rds, name, rec, says, trees, {==}, got,
        e => walk_got(tl, dir, hub, rs, base, rds, name, rec, says, trees, e))

# LAW: two names that differ, differ either way round
law differ_back:
  for +aa: String
  for +bb: String
  for hit: Bool
  for +eh: {String.eq(bb, aa) == hit : Bool}
  for ne: {String.eq(aa, bb) == False{} : Bool}
  {hit == False{} : Bool}

def differ_back(aa, bb, hit, eh, ne):
  match hit:
    case False{}:
      {==}
    case True{}:
      +one = Str.string_eq_true(bb, aa, eh)
      Equal.trans(Bool, True{}, String.eq(aa, aa), False{},
          Equal.sym(Bool, String.eq(aa, aa), True{}, Eq.string_eq_self(aa)),
        Equal.trans(Bool, String.eq(aa, aa), String.eq(aa, bb), False{},
          Equal.cong(String, Bool, x => String.eq(aa, x), aa, bb, Equal.sym(String, bb, aa, one)), ne))

# LAW: so of any two
law differ_sym:
  for +aa: String
  for +bb: String
  for ne: {String.eq(aa, bb) == False{} : Bool}
  {String.eq(bb, aa) == False{} : Bool}

def differ_sym(aa, bb, ne):
  differ_back(aa, bb, String.eq(bb, aa), {==}, ne)

# LAW: a ledger with no section of a name finds no record for it
law walk_misses:
  for ds: List<&2, M.Dep>
  for +dir: String
  for +hub: String
  for +rs: List<&2, Up.Reply>
  for +base: Open.Found
  for +rds: List<&2, M.Dep>
  for +name: String
  for +off: {D1.deps.miss(ds, name) == True{} : Bool}
  {M.find(List.append(&2, M.Dep, Open.found.deps(Open.deps.walk(ds, dir, hub, rs, base)), rds), name)
    == M.find(List.append(&2, M.Dep, Open.found.deps(base), rds), name) : M.Dep}

def walk_misses(ds, dir, hub, rs, base, rds, name, off):
  match ds:
    case []:
      {==}
    case +hd <> +tl:
      +far = Bool.not(String.eq(name, M.dep.name(hd)))
      Equal.trans(M.Dep,
        M.find(List.append(&2, M.Dep, Open.found.deps(Open.deps.walk(hd <> tl, dir, hub, rs, base)), rds), name),
        M.find(List.append(&2, M.Dep, Open.found.deps(Open.deps.walk(tl, dir, hub, rs, base)), rds), name),
        M.find(List.append(&2, M.Dep, Open.found.deps(base), rds), name),
        put_passes(Open.dep.one(dir, hub, hd, rs), M.dep.name(hd), Open.deps.walk(tl, dir, hub, rs, base), rds, name,
          differ_sym(name, M.dep.name(hd),
            Eq.not.true(String.eq(name, M.dep.name(hd)), Eq.and.left(far, D1.deps.miss(tl, name), off)))),
        walk_misses(tl, dir, hub, rs, base, rds, name, Eq.and.right(far, D1.deps.miss(tl, name), off)))

# LAW: nor does one whose section of that name holds a pin, when it is the
# only one
law walk_idle.hit:
  for hit: Bool
  for +hd: M.Dep
  for +tl: List<&2, M.Dep>
  for +dir: String
  for +hub: String
  for +rs: List<&2, Up.Reply>
  for +base: Open.Found
  for +rds: List<&2, M.Dep>
  for +name: String
  for +off: {D1.deps.miss(tl, M.dep.name(hd)) == True{} : Bool}
  for +eh: {String.eq(M.dep.name(hd), name) == hit : Bool}
  for whole: {Book.dep.whole(M.find.pick(hit, hd, M.find(tl, name))) == True{} : Bool}
  for ih: @e:{Book.dep.whole(M.find(tl, name)) == True{} : Bool}
    -> {M.find(List.append(&2, M.Dep, Open.found.deps(Open.deps.walk(tl, dir, hub, rs, base)), rds), name)
      == M.find(List.append(&2, M.Dep, Open.found.deps(base), rds), name) : M.Dep}
  {M.find(List.append(&2, M.Dep, Open.found.deps(Open.deps.walk(hd <> tl, dir, hub, rs, base)), rds), name)
    == M.find(List.append(&2, M.Dep, Open.found.deps(base), rds), name) : M.Dep}

def walk_idle.hit(hit, hd, tl, dir, hub, rs, base, rds, name, off, eh, whole, ih):
  match hit:
    case True{}:
      +rest = Open.deps.walk(tl, dir, hub, rs, base)
      %Equal.sym(Open.Res, Open.dep.one(dir, hub, hd, rs), Open.Idle{},
          Laws.pinned_not_resolved(dir, hub, hd, rs, whole))
        : {M.find(List.append(&2, M.Dep, Open.found.deps(Open.dep.put(_, M.dep.name(hd), rest)), rds), name)
          == M.find(List.append(&2, M.Dep, Open.found.deps(base), rds), name) : M.Dep}
      walk_misses(tl, dir, hub, rs, base, rds, name,
        Equal.trans(Bool, D1.deps.miss(tl, name), D1.deps.miss(tl, M.dep.name(hd)), True{},
          Equal.cong(String, Bool, x => D1.deps.miss(tl, x), name, M.dep.name(hd),
            Equal.sym(String, M.dep.name(hd), name, Str.string_eq_true(M.dep.name(hd), name, eh))), off))
    case False{}:
      Equal.trans(M.Dep,
        M.find(List.append(&2, M.Dep, Open.found.deps(Open.deps.walk(hd <> tl, dir, hub, rs, base)), rds), name),
        M.find(List.append(&2, M.Dep, Open.found.deps(Open.deps.walk(tl, dir, hub, rs, base)), rds), name),
        M.find(List.append(&2, M.Dep, Open.found.deps(base), rds), name),
        put_passes(Open.dep.one(dir, hub, hd, rs), M.dep.name(hd), Open.deps.walk(tl, dir, hub, rs, base), rds, name,
            eh),
        ih(whole))

# LAW: so of a whole ledger
law walk_idle:
  for ds: List<&2, M.Dep>
  for +dir: String
  for +hub: String
  for +rs: List<&2, Up.Reply>
  for +base: Open.Found
  for +rds: List<&2, M.Dep>
  for +name: String
  for +once: {D1.deps.once(ds) == True{} : Bool}
  for whole: {Book.dep.whole(M.find(ds, name)) == True{} : Bool}
  {M.find(List.append(&2, M.Dep, Open.found.deps(Open.deps.walk(ds, dir, hub, rs, base)), rds), name)
    == M.find(List.append(&2, M.Dep, Open.found.deps(base), rds), name) : M.Dep}

def walk_idle(ds, dir, hub, rs, base, rds, name, once, whole):
  match ds:
    case []:
      {==}
    case M.Dep{+nn, +hh, +ee, +ss} <> +tl:
      walk_idle.hit(String.eq(nn, name), M.Dep{nn, hh, ee, ss}, tl, dir, hub, rs, base, rds, name,
        Eq.and.left(D1.deps.miss(tl, nn), D1.deps.once(tl), once), {==}, whole,
        e => walk_idle(tl, dir, hub, rs, base, rds, name, Eq.and.right(D1.deps.miss(tl, nn), D1.deps.once(tl), once),
            e))

# LAW: tools find no record of a dependency
law tools_no_dep:
  for ts: List<&2, M.Cli>
  for +dir: String
  for +rs: List<&2, Up.Reply>
  {Open.found.deps(Open.tools.walk(ts, dir, rs)) == [] : List<&2, M.Dep>}

# LAW: nor does one of them
law tool_put_no_dep:
  for got: Open.Fill
  for +name: String
  for rest: Open.Found
  {Open.found.deps(Open.tool.put(got, name, rest)) == Open.found.deps(rest) : List<&2, M.Dep>}

def tool_put_no_dep(got, _name, rest):
  match got rest:
    case Open.Kept{} _:
      {==}
    case Open.Filled{_p, _s} Open.Found{_ds, _ts, _says, _trees, _asks, _bad}:
      {==}
    case Open.FillWant{_a} Open.Found{_ds, _ts, _says, _trees, _asks, _bad}:
      {==}
    case Open.FillNo{_w} Open.Found{_ds, _ts, _says, _trees, _asks, _bad}:
      {==}

def tools_no_dep(ts, dir, rs):
  match ts:
    case []:
      {==}
    case +hd <> +tl:
      Equal.trans(List<&2, M.Dep>, Open.found.deps(Open.tools.walk(hd <> tl, dir, rs)),
        Open.found.deps(Open.tools.walk(tl, dir, rs)),
          [],
        tool_put_no_dep(Open.tool.one(dir, hd, rs), M.tool.name(hd), Open.tools.walk(tl, dir, rs)),
        tools_no_dep(tl, dir, rs))

# ---------------------------------------------------------------------------
# the ledger, filled

# LAW: a filled dependency keeps its name
law pick_name:
  for hit: Bool
  for asked: M.Dep
  for rec: M.Dep
  {M.dep.name(Book.dep.pick(hit, asked, rec)) == M.dep.name(asked) : String}

def pick_name(hit, asked, rec):
  match hit asked rec:
    case True{} M.Dep{_n, _h, _e, _s} M.Dep{_rn, _rh, _re, _rs}:
      {==}
    case False{} M.Dep{_n, _h, _e, _s} M.Dep{_rn, _rh, _re, _rs}:
      {==}

# LAW: so a filled ledger names what it named
law fill_miss:
  for ds: List<&2, M.Dep>
  for +dir: String
  for +recs: List<&2, M.Dep>
  for +name: String
  {D1.deps.miss(Book.deps.fill(dir, ds, recs), name) == D1.deps.miss(ds, name) : Bool}

def fill_miss(ds, dir, recs, name):
  match ds:
    case []:
      {==}
    case +hd <> +tl:
      +rec = M.find(recs, M.dep.name(hd))
      %Equal.sym(String, M.dep.name(Book.dep.fill(dir, hd, rec)), M.dep.name(hd),
        pick_name(Book.dep.reads(dir, hd, rec), hd, rec))
        : {Bool.and(Bool.not(String.eq(name, _)), D1.deps.miss(Book.deps.fill(dir, tl, recs), name))
          == Bool.and(Bool.not(String.eq(name, M.dep.name(hd))), D1.deps.miss(tl, name)) : Bool}
      Equal.cong(Bool, Bool, b => Bool.and(Bool.not(String.eq(name, M.dep.name(hd))), b),
        D1.deps.miss(Book.deps.fill(dir, tl, recs), name), D1.deps.miss(tl, name), fill_miss(tl, dir, recs, name))

# LAW: and gives each name one section when it did
law fill_once:
  for ds: List<&2, M.Dep>
  for +dir: String
  for +recs: List<&2, M.Dep>
  {D1.deps.once(Book.deps.fill(dir, ds, recs)) == D1.deps.once(ds) : Bool}

def fill_once(ds, dir, recs):
  match ds:
    case []:
      {==}
    case +hd <> +tl:
      +rec = M.find(recs, M.dep.name(hd))
      +more = Book.deps.fill(dir, tl, recs)
      %Equal.sym(String, M.dep.name(Book.dep.fill(dir, hd, rec)), M.dep.name(hd),
        pick_name(Book.dep.reads(dir, hd, rec), hd, rec))
        : {Bool.and(D1.deps.miss(more, _), D1.deps.once(more))
          == Bool.and(D1.deps.miss(tl, M.dep.name(hd)), D1.deps.once(tl))
          : Bool}
      %Equal.sym(Bool, D1.deps.miss(more, M.dep.name(hd)), D1.deps.miss(tl, M.dep.name(hd)),
        fill_miss(tl, dir, recs, M.dep.name(hd)))
        : {Bool.and(_, D1.deps.once(more)) == Bool.and(D1.deps.miss(tl, M.dep.name(hd)), D1.deps.once(tl)) : Bool}
      Equal.cong(Bool, Bool, b => Bool.and(D1.deps.miss(tl, M.dep.name(hd)), b), D1.deps.once(more), D1.deps.once(tl),
        fill_once(tl, dir, recs))

# LAW: no record answers a section that asks for nothing
law nothing_fills:
  for +dir: String
  for rec: M.Dep
  {Book.dep.fill(dir, M.Dep{"", "", "", M.Hub{""}}, rec) == M.Dep{"", "", "", M.Hub{""}} : M.Dep}

def nothing_fills(_dir, rec):
  match rec:
    case M.Dep{_n, SNil{}, _e, _s}:
      {==}
    case M.Dep{_n, SCon{_c, _cs}, _e, M.Hub{_nv}}:
      {==}
    case M.Dep{_n, SCon{_c, _cs}, _e, M.Git{_u, _r, _t, _o, _nar, _v}}:
      {==}
    case M.Dep{_n, SCon{_c, _cs}, _e, M.Member{_p, _m}}:
      {==}

# LAW: a filled ledger's dependency of a name is that name's, filled
law find_fill.hit:
  for hit: Bool
  for +hd: M.Dep
  for +dir: String
  for +recs: List<&2, M.Dep>
  for +name: String
  for +later: M.Dep
  for +filled: M.Dep
  for eh: {String.eq(M.dep.name(hd), name) == hit : Bool}
  for ih: {filled == Book.dep.fill(dir, later, M.find(recs, name)) : M.Dep}
  {M.find.pick(hit, Book.dep.fill(dir, hd, M.find(recs, M.dep.name(hd))), filled)
    == Book.dep.fill(dir, M.find.pick(hit, hd, later), M.find(recs, name)) : M.Dep}

def find_fill.hit(hit, hd, dir, recs, name, _later, _filled, eh, ih):
  match hit:
    case True{}:
      Equal.cong(String, M.Dep, x => Book.dep.fill(dir, hd, M.find(recs, x)), M.dep.name(hd), name,
        Str.string_eq_true(M.dep.name(hd), name, eh))
    case False{}:
      ih

# LAW: so of a whole ledger
law find_fill:
  for ds: List<&2, M.Dep>
  for +dir: String
  for +recs: List<&2, M.Dep>
  for +name: String
  {M.find(Book.deps.fill(dir, ds, recs), name) == Book.dep.fill(dir, M.find(ds, name), M.find(recs, name)) : M.Dep}

# LAW: a dependency is found by its own name
law find_head:
  for hd: M.Dep
  for +tl: List<&2, M.Dep>
  for +name: String
  {M.find(hd <> tl, name) == M.find.pick(String.eq(M.dep.name(hd), name), hd, M.find(tl, name)) : M.Dep}

def find_head(hd, _tl, _name):
  match hd:
    case M.Dep{_n, _h, _e, _s}:
      {==}

def find_fill(ds, dir, recs, name):
  match ds:
    case []:
      Equal.sym(M.Dep, Book.dep.fill(dir, M.Dep{"", "", "", M.Hub{""}}, M.find(recs, name)),
          M.Dep{"", "", "", M.Hub{""}},
        nothing_fills(dir, M.find(recs, name)))
    case +hd <> +tl:
      +rec = M.find(recs, M.dep.name(hd))
      +own = Book.dep.fill(dir, hd, rec)
      +more = Book.deps.fill(dir, tl, recs)
      %Equal.sym(M.Dep, M.find(own <> more, name),
        M.find.pick(String.eq(M.dep.name(own), name), own, M.find(more, name)), find_head(own, more, name))
        : {_ == Book.dep.fill(dir, M.find(hd <> tl, name), M.find(recs, name)) : M.Dep}
      %Equal.sym(M.Dep, M.find(hd <> tl, name), M.find.pick(String.eq(M.dep.name(hd), name), hd, M.find(tl, name)),
        find_head(hd, tl, name))
        : {M.find.pick(String.eq(M.dep.name(own), name), own, M.find(more, name))
          == Book.dep.fill(dir, _, M.find(recs, name)) : M.Dep}
      %Equal.sym(String, M.dep.name(own), M.dep.name(hd), pick_name(Book.dep.reads(dir, hd, rec), hd, rec))
        : {M.find.pick(String.eq(_, name), own, M.find(more, name))
          == Book.dep.fill(dir, M.find.pick(String.eq(M.dep.name(hd), name), hd, M.find(tl, name)), M.find(recs, name))
          : M.Dep}
      find_fill.hit(String.eq(M.dep.name(hd), name), hd, dir, recs, name, M.find(tl, name), M.find(more, name), {==},
        find_fill(tl, dir, recs, name))

# LAW: a section something was found for holds no pin
law got_open.at:
  for whole: Bool
  for +dir: String
  for +hub: String
  for +dep: M.Dep
  for +rs: List<&2, Up.Reply>
  for +rec: M.Dep
  for +says: List<&2, String>
  for +trees: List<&2, Up.Laid>
  for ew: {Book.dep.whole(dep) == whole : Bool}
  for got: {Open.dep.one(dir, hub, dep, rs) == Open.Got{rec, says, trees} : Open.Res}
  {whole == False{} : Bool}

def got_open.at(whole, dir, hub, dep, rs, rec, says, trees, ew, got):
  match whole:
    case False{}:
      {==}
    case True{}:
      Eq.bit.absurd(&2, {True{} == False{} : Bool},
        Equal.cong(Open.Res, Bool, r => Laws.found(r), Open.Idle{}, Open.Got{rec, says, trees},
          Equal.trans(Open.Res, Open.Idle{}, Open.dep.one(dir, hub, dep, rs), Open.Got{rec, says, trees},
            Equal.sym(Open.Res, Open.dep.one(dir, hub, dep, rs), Open.Idle{},
              Laws.pinned_not_resolved(dir, hub, dep, rs, ew)), got)))

# LAW: a section that reads with a record holds that record's pin
law read_whole:
  for +dir: String
  for asked: M.Dep
  for rec: M.Dep
  for +reads: {Book.dep.reads(dir, asked, rec) == True{} : Bool}
  {Book.dep.whole(Book.dep.join(asked, rec)) == True{} : Bool}

# LAW: whatever else is asked of it
law or_true:
  for bb: Bool
  {Bool.or(bb, True{}) == True{} : Bool}

def or_true(bb):
  match bb:
    case True{}:
      {==}
    case False{}:
      {==}

def read_whole(dir, asked, rec, reads):
  match asked rec:
    case M.Dep{+an, +ah, +ae, +asrc} M.Dep{+rn, +rh, +re, +rsrc}:
      +open = Bool.not(Book.dep.whole(M.Dep{an, ah, ae, asrc}))
      +more = Bool.and(Book.same.if(ae, re), Book.source.answers(dir, asrc, rsrc))
      %Equal.sym(Bool, Bool.not(String.is_empty(rh)), True{},
        Eq.and.left(Bool.not(String.is_empty(rh)), more,
          Eq.and.right(open, Book.dep.answers(dir, M.Dep{an, ah, ae, asrc}, M.Dep{rn, rh, re, rsrc}), reads)))
        : {Bool.or(Book.is.member(Book.source.join(asrc, rsrc)), _) == True{} : Bool}
      or_true(Book.is.member(Book.source.join(asrc, rsrc)))

# LAW: a record's name says nothing about what it answers
law named_answers:
  for +dir: String
  for asked: M.Dep
  for rec: M.Dep
  for +name: String
  {Book.dep.answers(dir, asked, Open.named(rec, name)) == Book.dep.answers(dir, asked, rec) : Bool}

def named_answers(_dir, asked, rec, _name):
  match asked rec:
    case M.Dep{_an, _ah, _ae, _as} M.Dep{_rn, _rh, _re, _rs}:
      {==}

# LAW: nor about what the ask reads as with it
law named_join:
  for asked: M.Dep
  for rec: M.Dep
  for +name: String
  {Book.dep.join(asked, Open.named(rec, name)) == Book.dep.join(asked, rec) : M.Dep}

def named_join(asked, rec, _name):
  match asked rec:
    case M.Dep{_an, _ah, _ae, _as} M.Dep{_rn, _rh, _re, _rs}:
      {==}

# LAW: a section that something was found for reads with it, whatever the lock
# held for it before
law found_joins.at:
  for hit: Bool
  for +dir: String
  for +hub: String
  for +asked: M.Dep
  for +was: M.Dep
  for +rs: List<&2, Up.Reply>
  for +name: String
  for +rec: M.Dep
  for +says: List<&2, String>
  for +trees: List<&2, Up.Laid>
  for +eh: {Book.dep.reads(dir, asked, was) == hit : Bool}
  for +got: {Open.dep.one(dir, hub, Book.dep.pick(hit, asked, was), rs) == Open.Got{rec, says, trees} : Open.Res}
  {Book.dep.fill(dir, asked, Open.named(rec, name)) == Book.dep.join(Book.dep.pick(hit, asked, was), rec) : M.Dep}

def found_joins.at(hit, dir, hub, asked, was, rs, name, rec, says, trees, eh, got):
  match hit:
    case True{}:
      +now = Book.dep.join(asked, was)
      Eq.bit.absurd2(&2, {Book.dep.fill(dir, asked, Open.named(rec, name)) == Book.dep.join(now, rec) : M.Dep},
        Equal.trans(Bool, True{}, Book.dep.whole(now), False{},
          Equal.sym(Bool, Book.dep.whole(now), True{}, read_whole(dir, asked, was, eh)),
          got_open.at(Book.dep.whole(now), dir, hub, now, rs, rec, says, trees, {==}, got)))
    case False{}:
      %Equal.sym(Bool, Book.dep.whole(asked), False{},
        got_open.at(Book.dep.whole(asked), dir, hub, asked, rs, rec, says, trees, {==}, got))
        : {Book.dep.pick(Bool.and(Bool.not(_), Book.dep.answers(dir, asked, Open.named(rec, name))), asked,
            Open.named(rec, name)) == Book.dep.join(asked, rec) : M.Dep}
      %Equal.sym(Bool, Book.dep.answers(dir, asked, Open.named(rec, name)), True{},
        Equal.trans(Bool, Book.dep.answers(dir, asked, Open.named(rec, name)), Book.dep.answers(dir, asked, rec),
            True{},
          named_answers(dir, asked, rec, name), Laws.found_answers(dir, hub, asked, rs, rec, says, trees, got)))
        : {Book.dep.pick(_, asked, Open.named(rec, name)) == Book.dep.join(asked, rec) : M.Dep}
      named_join(asked, rec, name)

# ez.toml's asks with what was found for them ahead of the lock's pins
def refilled(
  +dir: String,
  +asks: M.Read,
  +rds: List<&2, M.Dep>,
  +rts: List<&2, M.Cli>,
  +rs: List<&2, Up.Reply>
) -> M.Read:
  +found = Open.found.of(Book.filled(dir, asks, L.Pins{rds, rts}), dir, rs)
  Book.filled(dir, asks, L.Pins{List.append(&2, M.Dep, Open.found.deps(found), rds),
    List.append(&2, M.Cli, Open.found.tools(found), rts)})

# LAW: in them, a dependency that something was found for reads with it
law refilled_got:
  for +dir: String
  for asks: M.Read
  for +rds: List<&2, M.Dep>
  for +rts: List<&2, M.Cli>
  for +rs: List<&2, Up.Reply>
  for +name: String
  for +rec: M.Dep
  for +says: List<&2, String>
  for +trees: List<&2, Up.Laid>
  for +got: {Open.dep.one(dir, M.hub_of(Book.filled(dir, asks, L.Pins{rds, rts})),
    M.dep(Book.filled(dir, asks, L.Pins{rds, rts}), name), rs) == Open.Got{rec, says, trees} : Open.Res}
  {M.dep(refilled(dir, asks, rds, rts, rs), name)
    == Book.dep.join(M.dep(Book.filled(dir, asks, L.Pins{rds, rts}), name), rec) : M.Dep}

def refilled_got(dir, asks, rds, rts, rs, name, rec, says, trees, got):
  match asks:
    case M.Bad{+why}:
      Eq.bit.absurd(&2, {M.dep(refilled(dir, M.Bad{why}, rds, rts, rs), name)
          == Book.dep.join(M.dep(M.Bad{why}, name), rec) : M.Dep},
        Equal.cong(Open.Res, Bool, r => Laws.found(r),
            Open.dep.one(dir, M.hub_of(M.Bad{why}), M.dep(M.Bad{why}, name), rs),
          Open.Got{rec, says, trees}, got))
    case M.Good{M.Manifest{_n, _e, _b, +hub, _pa, _pv, +ds, +ts}}:
      +fds = Book.deps.fill(dir, ds, rds)
      +base = Open.tools.walk(Book.tools.fill(dir, ts, rts), dir, rs)
      +recs = List.append(&2, M.Dep, Open.found.deps(Open.deps.walk(fds, dir, M.hub.or(hub), rs, base)), rds)
      +ask = M.find(ds, name)
      +was = M.find(rds, name)
      %Equal.sym(M.Dep, M.find(Book.deps.fill(dir, ds, recs), name), Book.dep.fill(dir, ask, M.find(recs, name)),
        find_fill(ds, dir, recs, name)) : {_ == Book.dep.join(M.find(fds, name), rec) : M.Dep}
      %Equal.sym(M.Dep, M.find(recs, name), Open.named(rec, name),
        walk_got(fds, dir, M.hub.or(hub), rs, base, rds, name, rec, says, trees, got))
        : {Book.dep.fill(dir, ask, _) == Book.dep.join(M.find(fds, name), rec) : M.Dep}
      +same = find_fill(ds, dir, rds, name)
      %Equal.sym(M.Dep, M.find(fds, name), Book.dep.fill(dir, ask, was), same)
        : {Book.dep.fill(dir, ask, Open.named(rec, name)) == Book.dep.join(_, rec) : M.Dep}
      found_joins.at(Book.dep.reads(dir, ask, was), dir, M.hub.or(hub), ask, was, rs, name, rec, says, trees, {==},
        Equal.trans(Open.Res, Open.dep.one(dir, M.hub.or(hub), Book.dep.fill(dir, ask, was), rs),
          Open.dep.one(dir, M.hub.or(hub), M.find(fds, name), rs), Open.Got{rec, says, trees},
          Equal.cong(M.Dep, Open.Res, d => Open.dep.one(dir, M.hub.or(hub), d, rs), Book.dep.fill(dir, ask, was),
            M.find(fds, name), Equal.sym(M.Dep, M.find(fds, name), Book.dep.fill(dir, ask, was), same)), got))

# LAW: and one that holds a pin reads as it did
law refilled_stays:
  for +dir: String
  for asks: M.Read
  for +rds: List<&2, M.Dep>
  for +rts: List<&2, M.Cli>
  for +rs: List<&2, Up.Reply>
  for +name: String
  for +once: {D1.once(asks) == True{} : Bool}
  for +whole: {Book.dep.whole(M.dep(Book.filled(dir, asks, L.Pins{rds, rts}), name)) == True{} : Bool}
  {M.dep(refilled(dir, asks, rds, rts, rs), name) == M.dep(Book.filled(dir, asks, L.Pins{rds, rts}), name) : M.Dep}

def refilled_stays(dir, asks, rds, rts, rs, name, once, whole):
  match asks:
    case M.Bad{_why}:
      {==}
    case M.Good{M.Manifest{_n, _e, _b, +hub, _pa, _pv, +ds, +ts}}:
      +fds = Book.deps.fill(dir, ds, rds)
      +fts = Book.tools.fill(dir, ts, rts)
      +base = Open.tools.walk(fts, dir, rs)
      +recs = List.append(&2, M.Dep, Open.found.deps(Open.deps.walk(fds, dir, M.hub.or(hub), rs, base)), rds)
      +ask = M.find(ds, name)
      %Equal.sym(M.Dep, M.find(Book.deps.fill(dir, ds, recs), name), Book.dep.fill(dir, ask, M.find(recs, name)),
        find_fill(ds, dir, recs, name)) : {_ == M.find(fds, name) : M.Dep}
      %Equal.sym(M.Dep, M.find(recs, name), M.find(List.append(&2, M.Dep, Open.found.deps(base), rds), name),
        walk_idle(fds, dir, M.hub.or(hub), rs, base, rds, name,
          Equal.trans(Bool, D1.deps.once(fds), D1.deps.once(ds), True{}, fill_once(ds, dir, rds),
            Eq.and.left(D1.deps.once(ds), D1.tools.once(ts), once)), whole))
        : {Book.dep.fill(dir, ask, _) == M.find(fds, name) : M.Dep}
      %Equal.sym(List<&2, M.Dep>, Open.found.deps(base), [], tools_no_dep(fts, dir, rs))
        : {Book.dep.fill(dir, ask, M.find(List.append(&2, M.Dep, _, rds), name)) == M.find(fds, name) : M.Dep}
      Equal.sym(M.Dep, M.find(fds, name), Book.dep.fill(dir, ask, M.find(rds, name)), find_fill(ds, dir, rds, name))

# LAW: so of a book, for one that something was found for
law full_got:
  for book: Book.Book
  for +rs: List<&2, Up.Reply>
  for +name: String
  for +rec: M.Dep
  for +says: List<&2, String>
  for +trees: List<&2, Up.Laid>
  for +got: {Open.dep.one(Book.dir(book), M.hub_of(Book.asked(book)), M.dep(Book.asked(book), name), rs)
    == Open.Got{rec, says, trees} : Open.Res}
  {M.dep(Book.asked(full(book, rs)), name) == Book.dep.join(M.dep(Book.asked(book), name), rec) : M.Dep}

def full_got(book, rs, name, rec, says, trees, got):
  match book:
    case Book.Book{+text, +dir, L.Pins{+rds, +rts}}:
      refilled_got(dir, M.parse(text), rds, rts, rs, name, rec, says, trees, got)

# LAW: and for one that holds a pin
law full_stays:
  for book: Book.Book
  for +rs: List<&2, Up.Reply>
  for +name: String
  for +once: {D1.once(M.parse(Book.text(book))) == True{} : Bool}
  for +whole: {Book.dep.whole(M.dep(Book.asked(book), name)) == True{} : Bool}
  {M.dep(Book.asked(full(book, rs)), name) == M.dep(Book.asked(book), name) : M.Dep}

def full_stays(book, rs, name, once, whole):
  match book:
    case Book.Book{+text, +dir, L.Pins{+rds, +rts}}:
      refilled_stays(dir, M.parse(text), rds, rts, rs, name, once, whole)

def Laws.resolved_dep_reads(book, rs, name, rec, says, trees, open, go, got):
  Equal.trans(M.Dep, M.dep(Up.next.model(Open.next(book, rs)), name), M.dep(Book.asked(full(book, rs)), name),
    Book.dep.join(M.dep(Book.asked(book), name), rec),
    Equal.cong(M.Read, M.Dep, r => M.dep(r, name), Up.next.model(Open.next(book, rs)), Book.asked(full(book, rs)),
      goes.made(Open.next(book, rs), Book.asked(full(book, rs)), open_goes(book, rs, open, go))),
    full_got(book, rs, name, rec, says, trees, got))

# LAW: a pinned dependency stays, whether or not something is open
law stays_either:
  for shut: Bool
  for +book: Book.Book
  for +rs: List<&2, Up.Reply>
  for +name: String
  for +es: {Open.closed(Book.asked(book)) == shut : Bool}
  for +once: {D1.once(M.parse(Book.text(book))) == True{} : Bool}
  for +go: {String.is_empty(Up.next.stop(Open.next(book, rs))) == True{} : Bool}
  for +whole: {Book.dep.whole(M.dep(Book.asked(book), name)) == True{} : Bool}
  {M.dep(Up.next.model(Open.next(book, rs)), name) == M.dep(Book.asked(book), name) : M.Dep}

def stays_either(shut, book, rs, name, es, once, go, whole):
  match shut:
    case True{}:
      Equal.cong(M.Read, M.Dep, r => M.dep(r, name), Up.next.model(Open.next(book, rs)), Book.asked(book),
        shut_goes(book, rs, es))
    case False{}:
      Equal.trans(M.Dep, M.dep(Up.next.model(Open.next(book, rs)), name), M.dep(Book.asked(full(book, rs)), name),
        M.dep(Book.asked(book), name),
        Equal.cong(M.Read, M.Dep, r => M.dep(r, name), Up.next.model(Open.next(book, rs)),
          Book.asked(full(book, rs)),
          goes.made(Open.next(book, rs), Book.asked(full(book, rs)), open_goes(book, rs, es, go))),
        full_stays(book, rs, name, once, whole))

def Laws.other_deps_stay(book, rs, name, once, go, whole):
  stays_either(Open.closed(Book.asked(book)), book, rs, name, {==}, once, go, whole)

# ---------------------------------------------------------------------------
# a tool by its name, so

# a tool's record under a name
def rec.of(name: String, pin: M.Source) -> M.Cli:
  M.Cli{name, "", "", pin}

# LAW: a tool's record filed under a name is the section's
law tput_got:
  for +pin: M.Source
  for +says: List<&2, String>
  for +name: String
  for rest: Open.Found
  {Open.found.tools(Open.tool.put(Open.Filled{pin, says}, name, rest)) == rec.of(name, pin) <> Open.found.tools(rest)
    : List<&2, M.Cli>}

def tput_got(_pin, _says, _name, rest):
  match rest:
    case Open.Found{_ds, _ts, _says2, _trees2, _asks, _bad}:
      {==}

# LAW: what was found for a tool of another name does not change what is found
# for this one
law tput_passes:
  for got: Open.Fill
  for +nn: String
  for rest: Open.Found
  for +rts: List<&2, M.Cli>
  for +name: String
  for ne: {String.eq(nn, name) == False{} : Bool}
  {M.tool.find(List.append(&2, M.Cli, Open.found.tools(Open.tool.put(got, nn, rest)), rts), name)
    == M.tool.find(List.append(&2, M.Cli, Open.found.tools(rest), rts), name) : M.Cli}

def tput_passes(got, nn, rest, rts, name, ne):
  match got rest:
    case Open.Kept{} _:
      {==}
    case Open.Filled{+pin, _s} Open.Found{_ds, +ts, _says, _trees, _asks, _bad}:
      +more = M.tool.find(List.append(&2, M.Cli, ts, rts), name)
      %Equal.sym(Bool, String.eq(nn, name), False{}, ne) : {M.tool.find.pick(_, rec.of(nn, pin), more) == more : M.Cli}
      {==}
    case Open.FillWant{_a} Open.Found{_ds, _ts, _says, _trees, _asks, _bad}:
      {==}
    case Open.FillNo{_w} Open.Found{_ds, _ts, _says, _trees, _asks, _bad}:
      {==}

# LAW: the walk's record for the tool of a name is the first of that name
law twalk_got.hit:
  for hit: Bool
  for +hd: M.Cli
  for +rest: Open.Found
  for +later: M.Cli
  for +dir: String
  for +rs: List<&2, Up.Reply>
  for +rts: List<&2, M.Cli>
  for +name: String
  for +pin: M.Source
  for +says: List<&2, String>
  for +eh: {String.eq(M.tool.name(hd), name) == hit : Bool}
  for got: {Open.tool.one(dir, M.tool.find.pick(hit, hd, later), rs) == Open.Filled{pin, says} : Open.Fill}
  for ih: @e:{Open.tool.one(dir, later, rs) == Open.Filled{pin, says} : Open.Fill}
    -> {M.tool.find(List.append(&2, M.Cli, Open.found.tools(rest), rts), name) == rec.of(name, pin) : M.Cli}
  {M.tool.find(List.append(&2, M.Cli,
    Open.found.tools(Open.tool.put(Open.tool.one(dir, hd, rs), M.tool.name(hd), rest)), rts),
      name) == rec.of(name, pin) : M.Cli}

def twalk_got.hit(hit, hd, rest, _later, dir, rs, rts, name, pin, says, eh, got, ih):
  match hit:
    case True{}:
      %Equal.sym(Open.Fill, Open.tool.one(dir, hd, rs), Open.Filled{pin, says}, got)
        : {M.tool.find(List.append(&2, M.Cli, Open.found.tools(Open.tool.put(_, M.tool.name(hd), rest)), rts), name)
          == rec.of(name, pin) : M.Cli}
      %Equal.sym(String, M.tool.name(hd), name, Str.string_eq_true(M.tool.name(hd), name, eh))
        : {M.tool.find(List.append(&2, M.Cli, Open.found.tools(Open.tool.put(Open.Filled{pin, says}, _, rest)), rts),
          name)
          == rec.of(name, pin) : M.Cli}
      %Equal.sym(List<&2, M.Cli>, Open.found.tools(Open.tool.put(Open.Filled{pin, says}, name, rest)),
        rec.of(name, pin) <> Open.found.tools(rest), tput_got(pin, says, name, rest))
        : {M.tool.find(List.append(&2, M.Cli, _, rts), name) == rec.of(name, pin) : M.Cli}
      %Equal.sym(Bool, String.eq(name, name), True{}, Eq.string_eq_self(name))
        : {M.tool.find.pick(_, rec.of(name, pin),
          M.tool.find(List.append(&2, M.Cli, Open.found.tools(rest), rts), name))
          == rec.of(name, pin) : M.Cli}
      {==}
    case False{}:
      Equal.trans(M.Cli,
        M.tool.find(List.append(&2, M.Cli,
          Open.found.tools(Open.tool.put(Open.tool.one(dir, hd, rs), M.tool.name(hd), rest)),
          rts), name),
        M.tool.find(List.append(&2, M.Cli, Open.found.tools(rest), rts), name), rec.of(name, pin),
        tput_passes(Open.tool.one(dir, hd, rs), M.tool.name(hd), rest, rts, name, eh), ih(got))

# whether something was found
def is.filled(got: Open.Fill) -> Bool:
  match got:
    case Open.Filled{_p, _s}:
      True{}
    case Open.Kept{}:
      False{}
    case Open.FillWant{_a}:
      False{}
    case Open.FillNo{_w}:
      False{}

# LAW: so of a whole ledger
law twalk_got:
  for ts: List<&2, M.Cli>
  for +dir: String
  for +rs: List<&2, Up.Reply>
  for +rts: List<&2, M.Cli>
  for +name: String
  for +pin: M.Source
  for +says: List<&2, String>
  for got: {Open.tool.one(dir, M.tool.find(ts, name), rs) == Open.Filled{pin, says} : Open.Fill}
  {M.tool.find(List.append(&2, M.Cli, Open.found.tools(Open.tools.walk(ts, dir, rs)), rts), name)
    == rec.of(name, pin) : M.Cli}

def twalk_got(ts, dir, rs, rts, name, pin, says, got):
  match ts:
    case []:
      Eq.bit.absurd(&2, {M.tool.find(rts, name) == rec.of(name, pin) : M.Cli},
        Equal.cong(Open.Fill, Bool, r => is.filled(r), Open.tool.one(dir, M.tool.find([], name), rs),
          Open.Filled{pin, says}, got))
    case +hd <> +tl:
      twalk_got.hit(String.eq(M.tool.name(hd), name), hd, Open.tools.walk(tl, dir, rs), M.tool.find(tl, name), dir, rs,
        rts, name, pin, says, {==}, got, e => twalk_got(tl, dir, rs, rts, name, pin, says, e))

# LAW: a ledger with no tool of a name finds no record for it
law twalk_misses:
  for ts: List<&2, M.Cli>
  for +dir: String
  for +rs: List<&2, Up.Reply>
  for +rts: List<&2, M.Cli>
  for +name: String
  for +off: {D1.tools.miss(ts, name) == True{} : Bool}
  {M.tool.find(List.append(&2, M.Cli, Open.found.tools(Open.tools.walk(ts, dir, rs)), rts), name)
    == M.tool.find(rts, name)
    : M.Cli}

def twalk_misses(ts, dir, rs, rts, name, off):
  match ts:
    case []:
      {==}
    case +hd <> +tl:
      +far = Bool.not(String.eq(name, M.tool.name(hd)))
      +rest = Open.tools.walk(tl, dir, rs)
      Equal.trans(M.Cli,
        M.tool.find(List.append(&2, M.Cli, Open.found.tools(Open.tools.walk(hd <> tl, dir, rs)), rts), name),
        M.tool.find(List.append(&2, M.Cli, Open.found.tools(rest), rts), name), M.tool.find(rts, name),
        tput_passes(Open.tool.one(dir, hd, rs), M.tool.name(hd), rest, rts, name,
          differ_sym(name, M.tool.name(hd),
            Eq.not.true(String.eq(name, M.tool.name(hd)), Eq.and.left(far, D1.tools.miss(tl, name), off)))),
        twalk_misses(tl, dir, rs, rts, name, Eq.and.right(far, D1.tools.miss(tl, name), off)))

# LAW: nor does one whose tool of that name is not open, when it is the only
# one
law twalk_kept.hit:
  for hit: Bool
  for +hd: M.Cli
  for +tl: List<&2, M.Cli>
  for +dir: String
  for +rs: List<&2, Up.Reply>
  for +rts: List<&2, M.Cli>
  for +name: String
  for +off: {D1.tools.miss(tl, M.tool.name(hd)) == True{} : Bool}
  for +eh: {String.eq(M.tool.name(hd), name) == hit : Bool}
  for shut: {Open.tool.open(M.tool.source(M.tool.find.pick(hit, hd, M.tool.find(tl, name)))) == False{} : Bool}
  for ih: @e:{Open.tool.open(M.tool.source(M.tool.find(tl, name))) == False{} : Bool}
    -> {M.tool.find(List.append(&2, M.Cli, Open.found.tools(Open.tools.walk(tl, dir, rs)), rts), name)
      == M.tool.find(rts, name) : M.Cli}
  {M.tool.find(List.append(&2, M.Cli, Open.found.tools(Open.tools.walk(hd <> tl, dir, rs)), rts), name)
    == M.tool.find(rts, name) : M.Cli}

def twalk_kept.hit(hit, hd, tl, dir, rs, rts, name, off, eh, shut, ih):
  match hit:
    case True{}:
      +rest = Open.tools.walk(tl, dir, rs)
      %Equal.sym(Open.Fill, Open.tool.one(dir, hd, rs), Open.Kept{}, Laws.pinned_tool_not_resolved(dir, hd, rs, shut))
        : {M.tool.find(List.append(&2, M.Cli, Open.found.tools(Open.tool.put(_, M.tool.name(hd), rest)), rts), name)
          == M.tool.find(rts, name) : M.Cli}
      twalk_misses(tl, dir, rs, rts, name,
        Equal.trans(Bool, D1.tools.miss(tl, name), D1.tools.miss(tl, M.tool.name(hd)), True{},
          Equal.cong(String, Bool, x => D1.tools.miss(tl, x), name, M.tool.name(hd),
            Equal.sym(String, M.tool.name(hd), name, Str.string_eq_true(M.tool.name(hd), name, eh))), off))
    case False{}:
      Equal.trans(M.Cli,
        M.tool.find(List.append(&2, M.Cli, Open.found.tools(Open.tools.walk(hd <> tl, dir, rs)), rts), name),
        M.tool.find(List.append(&2, M.Cli, Open.found.tools(Open.tools.walk(tl, dir, rs)), rts),
          name), M.tool.find(rts, name),
        tput_passes(Open.tool.one(dir, hd, rs), M.tool.name(hd), Open.tools.walk(tl, dir, rs), rts, name, eh), ih(shut))

# LAW: so of a whole ledger
law twalk_kept:
  for ts: List<&2, M.Cli>
  for +dir: String
  for +rs: List<&2, Up.Reply>
  for +rts: List<&2, M.Cli>
  for +name: String
  for +once: {D1.tools.once(ts) == True{} : Bool}
  for shut: {Open.tool.open(M.tool.source(M.tool.find(ts, name))) == False{} : Bool}
  {M.tool.find(List.append(&2, M.Cli, Open.found.tools(Open.tools.walk(ts, dir, rs)), rts), name)
    == M.tool.find(rts, name)
    : M.Cli}

def twalk_kept(ts, dir, rs, rts, name, once, shut):
  match ts:
    case []:
      {==}
    case +hd <> +tl:
      +off = D1.tools.miss(tl, M.tool.name(hd))
      twalk_kept.hit(String.eq(M.tool.name(hd), name), hd, tl, dir, rs, rts, name,
        Eq.and.left(off, D1.tools.once(tl), once), {==}, shut,
        e => twalk_kept(tl, dir, rs, rts, name, Eq.and.right(off, D1.tools.once(tl), once), e))

# LAW: dependencies find no record of a tool
law deps_no_tool:
  for ds: List<&2, M.Dep>
  for +dir: String
  for +hub: String
  for +rs: List<&2, Up.Reply>
  for +base: Open.Found
  {Open.found.tools(Open.deps.walk(ds, dir, hub, rs, base)) == Open.found.tools(base) : List<&2, M.Cli>}

# LAW: nor does one of them
law put_no_tool:
  for res: Open.Res
  for +name: String
  for rest: Open.Found
  {Open.found.tools(Open.dep.put(res, name, rest)) == Open.found.tools(rest) : List<&2, M.Cli>}

def put_no_tool(res, _name, rest):
  match res rest:
    case Open.Idle{} _:
      {==}
    case Open.Got{_r, _s, _t} Open.Found{_ds, _ts, _says, _trees, _asks, _bad}:
      {==}
    case Open.Want{_a} Open.Found{_ds, _ts, _says, _trees, _asks, _bad}:
      {==}
    case Open.No{_w} Open.Found{_ds, _ts, _says, _trees, _asks, _bad}:
      {==}

def deps_no_tool(ds, dir, hub, rs, base):
  match ds:
    case []:
      {==}
    case +hd <> +tl:
      Equal.trans(List<&2, M.Cli>, Open.found.tools(Open.deps.walk(hd <> tl, dir, hub, rs, base)),
        Open.found.tools(Open.deps.walk(tl, dir, hub, rs, base)), Open.found.tools(base),
        put_no_tool(Open.dep.one(dir, hub, hd, rs), M.dep.name(hd), Open.deps.walk(tl, dir, hub, rs, base)),
        deps_no_tool(tl, dir, hub, rs, base))

# LAW: a filled tool keeps its name
law tfill_name:
  for +dir: String
  for tool: M.Cli
  for rec: M.Cli
  {M.tool.name(Book.tool.fill(dir, tool, rec)) == M.tool.name(tool) : String}

def tfill_name(_dir, tool, _rec):
  match tool:
    case M.Cli{_n, _e, _b, _s}:
      {==}

# LAW: so a filled ledger names the tools it named
law tfill_miss:
  for ts: List<&2, M.Cli>
  for +dir: String
  for +recs: List<&2, M.Cli>
  for +name: String
  {D1.tools.miss(Book.tools.fill(dir, ts, recs), name) == D1.tools.miss(ts, name) : Bool}

def tfill_miss(ts, dir, recs, name):
  match ts:
    case []:
      {==}
    case +hd <> +tl:
      %Equal.sym(String, M.tool.name(Book.tool.fill(dir, hd, M.tool.find(recs, M.tool.name(hd)))), M.tool.name(hd),
        tfill_name(dir, hd, M.tool.find(recs, M.tool.name(hd))))
        : {Bool.and(Bool.not(String.eq(name, _)), D1.tools.miss(Book.tools.fill(dir, tl, recs), name))
          == Bool.and(Bool.not(String.eq(name, M.tool.name(hd))), D1.tools.miss(tl, name)) : Bool}
      Equal.cong(Bool, Bool, b => Bool.and(Bool.not(String.eq(name, M.tool.name(hd))), b),
        D1.tools.miss(Book.tools.fill(dir, tl, recs), name), D1.tools.miss(tl, name), tfill_miss(tl, dir, recs, name))

# LAW: and gives each one section when it did
law tfill_once:
  for ts: List<&2, M.Cli>
  for +dir: String
  for +recs: List<&2, M.Cli>
  {D1.tools.once(Book.tools.fill(dir, ts, recs)) == D1.tools.once(ts) : Bool}

def tfill_once(ts, dir, recs):
  match ts:
    case []:
      {==}
    case +hd <> +tl:
      +more = Book.tools.fill(dir, tl, recs)
      %Equal.sym(String, M.tool.name(Book.tool.fill(dir, hd, M.tool.find(recs, M.tool.name(hd)))), M.tool.name(hd),
        tfill_name(dir, hd, M.tool.find(recs, M.tool.name(hd))))
        : {Bool.and(D1.tools.miss(more, _), D1.tools.once(more))
          == Bool.and(D1.tools.miss(tl, M.tool.name(hd)), D1.tools.once(tl)) : Bool}
      %Equal.sym(Bool, D1.tools.miss(more, M.tool.name(hd)), D1.tools.miss(tl, M.tool.name(hd)),
        tfill_miss(tl, dir, recs, M.tool.name(hd)))
        : {Bool.and(_, D1.tools.once(more)) == Bool.and(D1.tools.miss(tl, M.tool.name(hd)), D1.tools.once(tl)) : Bool}
      Equal.cong(Bool, Bool, b => Bool.and(D1.tools.miss(tl, M.tool.name(hd)), b), D1.tools.once(more),
        D1.tools.once(tl), tfill_once(tl, dir, recs))

# LAW: a filled ledger's tool of a name is that name's, filled
law tfind_fill.hit:
  for hit: Bool
  for +hd: M.Cli
  for +dir: String
  for +recs: List<&2, M.Cli>
  for +name: String
  for +later: M.Cli
  for +filled: M.Cli
  for eh: {String.eq(M.tool.name(hd), name) == hit : Bool}
  for ih: {filled == Book.tool.fill(dir, later, M.tool.find(recs, name)) : M.Cli}
  {M.tool.find.pick(hit, Book.tool.fill(dir, hd, M.tool.find(recs, M.tool.name(hd))), filled)
    == Book.tool.fill(dir, M.tool.find.pick(hit, hd, later), M.tool.find(recs, name)) : M.Cli}

def tfind_fill.hit(hit, hd, dir, recs, name, _later, _filled, eh, ih):
  match hit:
    case True{}:
      Equal.cong(String, M.Cli, x => Book.tool.fill(dir, hd, M.tool.find(recs, x)), M.tool.name(hd), name,
        Str.string_eq_true(M.tool.name(hd), name, eh))
    case False{}:
      ih

# LAW: so of a whole ledger
law tfind_fill:
  for ts: List<&2, M.Cli>
  for +dir: String
  for +recs: List<&2, M.Cli>
  for +name: String
  {M.tool.find(Book.tools.fill(dir, ts, recs), name)
    == Book.tool.fill(dir, M.tool.find(ts, name), M.tool.find(recs, name))
    : M.Cli}

def tfind_fill(ts, dir, recs, name):
  match ts:
    case []:
      {==}
    case +hd <> +tl:
      +rec = M.tool.find(recs, M.tool.name(hd))
      +own = Book.tool.fill(dir, hd, rec)
      +more = Book.tools.fill(dir, tl, recs)
      %Equal.sym(String, M.tool.name(own), M.tool.name(hd), tfill_name(dir, hd, rec))
        : {M.tool.find.pick(String.eq(_, name), own, M.tool.find(more, name))
          == Book.tool.fill(dir, M.tool.find.pick(String.eq(M.tool.name(hd), name), hd, M.tool.find(tl, name)),
            M.tool.find(recs, name)) : M.Cli}
      tfind_fill.hit(String.eq(M.tool.name(hd), name), hd, dir, recs, name, M.tool.find(tl, name),
        M.tool.find(more, name), {==}, tfind_fill(tl, dir, recs, name))

# LAW: a source that reads with a record holds that record's pin
law treads_whole:
  for +dir: String
  for src: M.Source
  for pin: M.Source
  for +reads: {Book.tool.reads(dir, src, pin) == True{} : Bool}
  {Book.source.whole(Book.source.join(src, pin)) == True{} : Bool}

def treads_whole(dir, src, pin, reads):
  match src pin:
    case M.Hub{_an} _:
      {==}
    case M.Member{_ap, _am} _:
      {==}
    case M.Git{+url, +rev, +tag, +root, +nar, +vend} M.Hub{+nv}:
      +open = Bool.not(Book.source.whole(M.Git{url, rev, tag, root, nar, vend}))
      Eq.bit.absurd(&2, {Book.source.whole(M.Git{url, rev, tag, root, nar, vend}) == True{} : Bool},
        Eq.and.right(open, False{}, reads))
    case M.Git{+url, +rev, +tag, +root, +nar, +vend} M.Member{+rp, +rm}:
      +open = Bool.not(Book.source.whole(M.Git{url, rev, tag, root, nar, vend}))
      Eq.bit.absurd(&2, {Book.source.whole(M.Git{url, rev, tag, root, nar, vend}) == True{} : Bool},
        Eq.and.right(open, False{}, reads))
    case M.Git{+url, +rev, +tag, +root, +nar, +vend} M.Git{+rurl, +rrev, +rtag, +rroot, +rnar, +rvend}:
      +asked : M.Source = M.Git{url, rev, tag, root, nar, vend}
      +held : M.Source = M.Git{rurl, rrev, rtag, rroot, rnar, rvend}
      Eq.and.left(Book.source.whole(held), Book.source.answers(dir, asked, held),
        Eq.and.right(Bool.not(Book.source.whole(asked)), Bool.and(Book.source.whole(held),
          Book.source.answers(dir, asked, held)), reads))

# LAW: a tool something was found for is open
law filled_open.at:
  for open: Bool
  for +dir: String
  for +tool: M.Cli
  for +rs: List<&2, Up.Reply>
  for +pin: M.Source
  for +says: List<&2, String>
  for eo: {Open.tool.open(M.tool.source(tool)) == open : Bool}
  for got: {Open.tool.one(dir, tool, rs) == Open.Filled{pin, says} : Open.Fill}
  {open == True{} : Bool}

def filled_open.at(open, dir, tool, rs, pin, says, eo, got):
  match open:
    case True{}:
      {==}
    case False{}:
      Eq.bit.absurd(&2, {False{} == True{} : Bool},
        Equal.cong(Open.Fill, Bool, r => is.filled(r), Open.Kept{}, Open.Filled{pin, says},
          Equal.trans(Open.Fill, Open.Kept{}, Open.tool.one(dir, tool, rs), Open.Filled{pin, says},
            Equal.sym(Open.Fill, Open.tool.one(dir, tool, rs), Open.Kept{},
              Laws.pinned_tool_not_resolved(dir, tool, rs, eo)), got)))

# LAW: a tool that something was found for reads with it, whatever the lock
# held for it before
law tfound_joins.at:
  for hit: Bool
  for +dir: String
  for +name: String
  for +entry: String
  for +bin: String
  for +src: M.Source
  for +was: M.Source
  for +rs: List<&2, Up.Reply>
  for +pin: M.Source
  for +says: List<&2, String>
  for +eh: {Book.tool.reads(dir, src, was) == hit : Bool}
  for +got: {Open.tool.one(dir, M.Cli{name, entry, bin, Book.tool.pick(hit, src, was)}, rs) == Open.Filled{pin, says}
    : Open.Fill}
  {M.Cli{name, entry, bin, Book.tool.pick(Book.tool.reads(dir, src, pin), src, pin)}
    == M.Cli{name, entry, bin, Book.source.join(Book.tool.pick(hit, src, was), pin)} : M.Cli}

def tfound_joins.at(hit, dir, name, entry, bin, src, was, rs, pin, says, eh, got):
  match hit:
    case True{}:
      +now = Book.source.join(src, was)
      +named = Bool.not(Bool.and(String.is_empty(M.source.rev(now)), String.is_empty(M.source.tag(now))))
      +whole = Eq.not.true(Book.source.whole(now), Eq.and.left(Bool.not(Book.source.whole(now)), named,
        filled_open.at(Open.tool.open(now), dir, M.Cli{name, entry, bin, now}, rs, pin, says, {==}, got)))
      Eq.bit.absurd2(&2, {M.Cli{name, entry, bin, Book.tool.pick(Book.tool.reads(dir, src, pin), src, pin)}
          == M.Cli{name, entry, bin, Book.source.join(now, pin)} : M.Cli},
        Equal.trans(Bool, True{}, Book.source.whole(now), False{},
          Equal.sym(Bool, Book.source.whole(now), True{}, treads_whole(dir, src, was, eh)), whole))
    case False{}:
      %Equal.sym(Bool, Book.tool.reads(dir, src, pin), True{},
        Laws.found_tool_reads(dir, M.Cli{name, entry, bin, src}, rs, pin, says, got))
        : {M.Cli{name, entry, bin, Book.tool.pick(_, src, pin)} == M.Cli{name, entry, bin, Book.source.join(src, pin)}
          : M.Cli}
      {==}

# LAW: so whatever the lock held
law tfound_joins:
  for +dir: String
  for tool: M.Cli
  for +was: M.Cli
  for +rs: List<&2, Up.Reply>
  for +name: String
  for +pin: M.Source
  for +says: List<&2, String>
  for +got: {Open.tool.one(dir, Book.tool.fill(dir, tool, was), rs) == Open.Filled{pin, says} : Open.Fill}
  {Book.tool.fill(dir, tool, rec.of(name, pin)) == Laws.tool.with(Book.tool.fill(dir, tool, was), pin) : M.Cli}

def tfound_joins(dir, tool, was, rs, _name, pin, says, got):
  match tool:
    case M.Cli{+nn, +entry, +bin, +src}:
      +held = M.tool.source(was)
      tfound_joins.at(Book.tool.reads(dir, src, held), dir, nn, entry, bin, src, held, rs, pin, says, {==}, got)

# LAW: in ez.toml with what was found, a tool that something was found for
# reads with it
law trefilled_got:
  for +dir: String
  for asks: M.Read
  for +rds: List<&2, M.Dep>
  for +rts: List<&2, M.Cli>
  for +rs: List<&2, Up.Reply>
  for +name: String
  for +pin: M.Source
  for +says: List<&2, String>
  for +got: {Open.tool.one(dir, M.tool.find(M.tools_of(Book.filled(dir, asks, L.Pins{rds, rts})), name), rs)
    == Open.Filled{pin, says} : Open.Fill}
  {M.tool.find(M.tools_of(refilled(dir, asks, rds, rts, rs)), name)
    == Laws.tool.with(M.tool.find(M.tools_of(Book.filled(dir, asks, L.Pins{rds, rts})), name), pin) : M.Cli}

def trefilled_got(dir, asks, rds, rts, rs, name, pin, says, got):
  match asks:
    case M.Bad{_why}:
      Eq.bit.absurd(&2, {M.tool.find([], name) == Laws.tool.with(M.tool.find([], name), pin) : M.Cli},
        Equal.cong(Open.Fill, Bool, r => is.filled(r), Open.tool.one(dir, M.tool.find([], name), rs),
          Open.Filled{pin, says}, got))
    case M.Good{M.Manifest{_n, _e, _b, +hub, _pa, _pv, +ds, +ts}}:
      +fds = Book.deps.fill(dir, ds, rds)
      +fts = Book.tools.fill(dir, ts, rts)
      +base = Open.tools.walk(fts, dir, rs)
      +ask = M.tool.find(ts, name)
      +was = M.tool.find(rts, name)
      +same = tfind_fill(ts, dir, rts, name)
      %Equal.sym(List<&2, M.Cli>, Open.found.tools(Open.deps.walk(fds, dir, M.hub.or(hub), rs, base)),
        Open.found.tools(base),
        deps_no_tool(fds, dir, M.hub.or(hub), rs, base))
        : {M.tool.find(Book.tools.fill(dir, ts, List.append(&2, M.Cli, _, rts)), name)
          == Laws.tool.with(M.tool.find(fts, name), pin) : M.Cli}
      +recs = List.append(&2, M.Cli, Open.found.tools(base), rts)
      %Equal.sym(M.Cli, M.tool.find(Book.tools.fill(dir, ts, recs), name),
        Book.tool.fill(dir, ask, M.tool.find(recs, name)), tfind_fill(ts, dir, recs, name))
        : {_ == Laws.tool.with(M.tool.find(fts, name), pin) : M.Cli}
      %Equal.sym(M.Cli, M.tool.find(recs, name), rec.of(name, pin), twalk_got(fts, dir, rs, rts, name, pin, says, got))
        : {Book.tool.fill(dir, ask, _) == Laws.tool.with(M.tool.find(fts, name), pin) : M.Cli}
      %Equal.sym(M.Cli, M.tool.find(fts, name), Book.tool.fill(dir, ask, was), same)
        : {Book.tool.fill(dir, ask, rec.of(name, pin)) == Laws.tool.with(_, pin) : M.Cli}
      tfound_joins(dir, ask, was, rs, name, pin, says,
        Equal.trans(Open.Fill, Open.tool.one(dir, Book.tool.fill(dir, ask, was), rs),
          Open.tool.one(dir, M.tool.find(fts, name), rs), Open.Filled{pin, says},
          Equal.cong(M.Cli, Open.Fill, t => Open.tool.one(dir, t, rs), Book.tool.fill(dir, ask, was),
            M.tool.find(fts, name), Equal.sym(M.Cli, M.tool.find(fts, name), Book.tool.fill(dir, ask, was), same)),
                got))

# LAW: and one that is not open reads as it did
law trefilled_stays:
  for +dir: String
  for asks: M.Read
  for +rds: List<&2, M.Dep>
  for +rts: List<&2, M.Cli>
  for +rs: List<&2, Up.Reply>
  for +name: String
  for +once: {D1.once(asks) == True{} : Bool}
  for +shut: {Open.tool.open(M.tool.source(M.tool.find(M.tools_of(Book.filled(dir, asks, L.Pins{rds, rts})), name)))
    == False{} : Bool}
  {M.tool.find(M.tools_of(refilled(dir, asks, rds, rts, rs)), name)
    == M.tool.find(M.tools_of(Book.filled(dir, asks, L.Pins{rds, rts})), name) : M.Cli}

def trefilled_stays(dir, asks, rds, rts, rs, name, once, shut):
  match asks:
    case M.Bad{_why}:
      {==}
    case M.Good{M.Manifest{_n, _e, _b, +hub, _pa, _pv, +ds, +ts}}:
      +fds = Book.deps.fill(dir, ds, rds)
      +fts = Book.tools.fill(dir, ts, rts)
      +base = Open.tools.walk(fts, dir, rs)
      +ask = M.tool.find(ts, name)
      +recs = List.append(&2, M.Cli, Open.found.tools(base), rts)
      %Equal.sym(List<&2, M.Cli>, Open.found.tools(Open.deps.walk(fds, dir, M.hub.or(hub), rs, base)),
        Open.found.tools(base),
        deps_no_tool(fds, dir, M.hub.or(hub), rs, base))
        : {M.tool.find(Book.tools.fill(dir, ts, List.append(&2, M.Cli, _, rts)), name) == M.tool.find(fts, name)
          : M.Cli}
      %Equal.sym(M.Cli, M.tool.find(Book.tools.fill(dir, ts, recs), name),
        Book.tool.fill(dir, ask, M.tool.find(recs, name)), tfind_fill(ts, dir, recs, name))
        : {_ == M.tool.find(fts, name) : M.Cli}
      %Equal.sym(M.Cli, M.tool.find(recs, name), M.tool.find(rts, name),
        twalk_kept(fts, dir, rs, rts, name,
          Equal.trans(Bool, D1.tools.once(fts), D1.tools.once(ts), True{}, tfill_once(ts, dir, rts),
            Eq.and.right(D1.deps.once(ds), D1.tools.once(ts), once)), shut))
        : {Book.tool.fill(dir, ask, _) == M.tool.find(fts, name) : M.Cli}
      Equal.sym(M.Cli, M.tool.find(fts, name), Book.tool.fill(dir, ask, M.tool.find(rts, name)),
        tfind_fill(ts, dir, rts, name))

# LAW: so of a book, for one that something was found for
law tfull_got:
  for book: Book.Book
  for +rs: List<&2, Up.Reply>
  for +name: String
  for +pin: M.Source
  for +says: List<&2, String>
  for +got: {Open.tool.one(Book.dir(book), M.tool.find(M.tools_of(Book.asked(book)), name), rs)
    == Open.Filled{pin, says}
    : Open.Fill}
  {M.tool.find(M.tools_of(Book.asked(full(book, rs))), name)
    == Laws.tool.with(M.tool.find(M.tools_of(Book.asked(book)), name), pin) : M.Cli}

def tfull_got(book, rs, name, pin, says, got):
  match book:
    case Book.Book{+text, +dir, L.Pins{+rds, +rts}}:
      trefilled_got(dir, M.parse(text), rds, rts, rs, name, pin, says, got)

# LAW: and for one that is not open
law tfull_stays:
  for book: Book.Book
  for +rs: List<&2, Up.Reply>
  for +name: String
  for +once: {D1.once(M.parse(Book.text(book))) == True{} : Bool}
  for +shut: {Open.tool.open(M.tool.source(M.tool.find(M.tools_of(Book.asked(book)), name))) == False{} : Bool}
  {M.tool.find(M.tools_of(Book.asked(full(book, rs))), name)
    == M.tool.find(M.tools_of(Book.asked(book)), name) : M.Cli}

def tfull_stays(book, rs, name, once, shut):
  match book:
    case Book.Book{+text, +dir, L.Pins{+rds, +rts}}:
      trefilled_stays(dir, M.parse(text), rds, rts, rs, name, once, shut)

def Laws.resolved_tool_reads(book, rs, name, pin, says, open, go, got):
  Equal.trans(M.Cli, M.tool.find(M.tools_of(Up.next.model(Open.next(book, rs))), name),
    M.tool.find(M.tools_of(Book.asked(full(book, rs))), name),
    Laws.tool.with(M.tool.find(M.tools_of(Book.asked(book)), name), pin),
    Equal.cong(M.Read, M.Cli, r => M.tool.find(M.tools_of(r), name), Up.next.model(Open.next(book, rs)),
      Book.asked(full(book, rs)),
          goes.made(Open.next(book, rs), Book.asked(full(book, rs)), open_goes(book, rs, open, go))),
    tfull_got(book, rs, name, pin, says, got))

# LAW: a tool that is not open stays, whether or not something else is
law tstays_either:
  for shut: Bool
  for +book: Book.Book
  for +rs: List<&2, Up.Reply>
  for +name: String
  for +es: {Open.closed(Book.asked(book)) == shut : Bool}
  for +once: {D1.once(M.parse(Book.text(book))) == True{} : Bool}
  for +go: {String.is_empty(Up.next.stop(Open.next(book, rs))) == True{} : Bool}
  for +kept: {Open.tool.open(M.tool.source(M.tool.find(M.tools_of(Book.asked(book)), name))) == False{} : Bool}
  {M.tool.find(M.tools_of(Up.next.model(Open.next(book, rs))), name) == M.tool.find(M.tools_of(Book.asked(book)), name)
    : M.Cli}

def tstays_either(shut, book, rs, name, es, once, go, kept):
  match shut:
    case True{}:
      Equal.cong(M.Read, M.Cli, r => M.tool.find(M.tools_of(r), name), Up.next.model(Open.next(book, rs)),
        Book.asked(book), shut_goes(book, rs, es))
    case False{}:
      Equal.trans(M.Cli, M.tool.find(M.tools_of(Up.next.model(Open.next(book, rs))), name),
        M.tool.find(M.tools_of(Book.asked(full(book, rs))), name), M.tool.find(M.tools_of(Book.asked(book)), name),
        Equal.cong(M.Read, M.Cli, r => M.tool.find(M.tools_of(r), name), Up.next.model(Open.next(book, rs)),
          Book.asked(full(book, rs)),
          goes.made(Open.next(book, rs), Book.asked(full(book, rs)), open_goes(book, rs, es, go))),
        tfull_stays(book, rs, name, once, kept))

def Laws.other_tools_stay(book, rs, name, once, go, shut):
  tstays_either(Open.closed(Book.asked(book)), book, rs, name, {==}, once, go, shut)
