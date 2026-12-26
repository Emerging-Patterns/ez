# A section of ez.toml that holds no pin, and that the lock being rewritten
# holds none for, is an open ask, and a plain `ez lock` resolves it. A hub
# package's name resolves to the hash the hub gives it, and its entry is the
# one asked for or the package's own (laws/HubEntryNamedLikePackage.bend). A tag or a commit resolves to the
# checkout at the commit the remote names for it: the package is the walk from
# the entry over that checkout, under the one of its names the project imports
# (laws/LostNameReadFromImports.bend), and its NAR hash is that checkout's. A tool's
# tag or commit resolves to the commit and its NAR hash. A manifest from the
# hub that is not the one its hash names resolves nothing.
#
# What an ask resolves to is a record like the ones the lock holds, and the
# ask reads with it the way it reads with the lock's
# (laws/AskReadsWithItsPin.bend). A record is only taken when it answers the
# ask: a section that also gives an entry, a root or a NAR hash its package
# does not have stops the lock. A lock that goes on leaves no ask open.
#
# Nothing else moves. An ask the lock already answers, and a section that
# holds its own pin, read as they did, and nobody is asked about them. ez.toml
# is not written (laws/PlainLockKeepsLedger.bend): what was resolved is in the
# lock, where the next command finds it (laws/LockIdempotent.bend).
#
# A tool with neither a tag nor a commit asks for nothing in particular, so it
# is left as it is, and the lock refuses it (laws/RevlessToolPinRefused.bend).
#
# The premise that no name is given two sections is eztoml's, as in
# laws/LockPinsReadBack.bend. That the hub's and the remotes' answers are what
# they said is trusted in src/lock/run.bend and src/git/git.bend.
import Base
import ../src/pkg/pkg.bend as K
import ../src/pkg/path.bend as Path
import ../src/pkg/entry.bend as Ent
import ../src/ez/named.bend as Named
import ../src/hub/hub.bend as Web
import ../src/git/git.bend as Git
import ../src/ledger/manifest.bend as M
import ../src/lock/lock.bend as L
import ../src/lock/up.bend as Up
import ../src/lock/book.bend as Book
import ../src/lock/open.bend as Open
import ./defs/SectionsGivenOnce.bend as D1

# LAW: a hub package's name resolves to the hash the hub gives it, with the
# entry asked for, or the package's own when none was
law hub_ask_resolved:
  for +dir: String
  for +hub: String
  for +name: String
  for +entry: String
  for +nv: String
  for +rs: List<&2, Up.Reply>
  for +text: String
  for +body: String
  for +given: {String.is_empty(nv) == False{} : Bool}
  for ruled: {K.name.ok(nv) == True{} : Bool}
  for said: {Up.text.said(rs, Up.HubName{hub, nv}) == Up.Said{text} : Up.Said}
  for +named: {L.hash.ok(String.trim(text)) == True{} : Bool}
  for served: {Up.heard(rs, Up.HubHas{hub, String.trim(text)}) == Up.Heard{Up.HubSaid{Web.Have{body}}} : Up.Heard}
  for right: {String.eq(Up.hash.of(body), String.trim(text)) == True{} : Bool}
  for held: {Bool.or(String.is_empty(entry), Ent.holds(L.manifest.files(String.lines(body)), Path.norm(entry)))
    == True{} : Bool}
  {Open.dep.one(dir, hub, M.Dep{name, "", entry, M.Hub{nv}}, rs)
    == Open.Got{M.Dep{name, String.trim(text),
        Ent.pick(String.is_empty(entry), Named.hub.part(nv), L.manifest.files(String.lines(body)), entry),
        M.Hub{nv}},
      Open.hub.says(nv, String.trim(text)), []} : Open.Res}

# whether something was found for an ask
def found(res: Open.Res) -> Bool:
  match res:
    case Open.Got{_rec, _says, _trees}:
      True{}
    case Open.Idle{}:
      False{}
    case Open.Want{_ask}:
      False{}
    case Open.No{_why}:
      False{}

# LAW: and to nothing when the manifest the hub serves for that hash is
# another package's
law other_manifest_refused:
  for +dir: String
  for +hub: String
  for +name: String
  for +entry: String
  for +nv: String
  for +rs: List<&2, Up.Reply>
  for +text: String
  for +body: String
  for given: {String.is_empty(nv) == False{} : Bool}
  for ruled: {K.name.ok(nv) == True{} : Bool}
  for said: {Up.text.said(rs, Up.HubName{hub, nv}) == Up.Said{text} : Up.Said}
  for named: {L.hash.ok(String.trim(text)) == True{} : Bool}
  for served: {Up.heard(rs, Up.HubHas{hub, String.trim(text)}) == Up.Heard{Up.HubSaid{Web.Have{body}}} : Up.Heard}
  for wrong: {String.eq(Up.hash.of(body), String.trim(text)) == False{} : Bool}
  {found(Open.dep.one(dir, hub, M.Dep{name, "", entry, M.Hub{nv}}, rs)) == False{} : Bool}

# the ref a git ask names: the commit when it gives one, and the tag otherwise
def ref(+rev: String, tag: String) -> String:
  Bool.pick(String, String.is_empty(rev), tag, rev)

# the entry its package is walked from: the one asked for, and otherwise the
# one the checkout's own ez.toml names
def entry.of(+entry: String, +fs: List<&2, K.Source>) -> String:
  Bool.pick(String, String.is_empty(entry), Git.entry.maybe(K.look(fs, "ez.toml")), entry)

# LAW: a git ask resolves to the checkout at the commit its ref names: the
# package walked there from its entry, under the name the committed sources
# import it by, and that checkout's NAR hash
law git_ask_resolved:
  for +dir: String
  for +hub: String
  for +name: String
  for +entry: String
  for +url: String
  for +rev: String
  for +tag: String
  for +root: String
  for +nar: String
  for +vend: Bool
  for +rs: List<&2, Up.Reply>
  for +to: String
  for +tt: String
  for +br: String
  for +tnar: String
  for +fs: List<&2, K.Source>
  for +at: String
  for +hash: String
  for +troot: String
  for +files: List<&2, K.Source>
  for +sums: List<&2, K.Item>
  for +used: List<&2, Up.Found>
  for +as: String
  for given: {String.is_empty(ref(rev, tag)) == False{} : Bool}
  for tip: {Up.follow(rs, Path.anchor(dir, url), ref(rev, tag)) == Up.At{to, tt, br} : Up.Tip}
  for tree: {Up.heard(rs, Up.Clone{Path.anchor(dir, url), to}) == Up.Heard{Up.Cloned{tnar, fs}} : Up.Heard}
  for there: {K.look(fs, Path.norm(entry.of(entry, fs))) == Some{at} : Maybe<&2, String>}
  for walk: {K.of.fuel(K.walk.fuel(fs), Path.norm(entry.of(entry, fs)), fs) == K.Walked{hash, troot, files, sums}
    : K.Walked}
  for srcs: {Up.sources(rs, Up.Committed{}) == Up.Srcs{used} : Up.Srcs}
  for named: {Open.git.name(hash, K.files_of(sums), Open.imported(used)) == as : String}
  for fits: {Book.dep.answers(dir, M.Dep{name, "", entry, M.Git{url, rev, tag, root, nar, vend}},
    M.Dep{name, as, entry.of(entry, fs), M.Git{Path.anchor(dir, url), to, tag, troot, tnar, False{}}}) == True{}
    : Bool}
  {Open.dep.one(dir, hub, M.Dep{name, "", entry, M.Git{url, rev, tag, root, nar, vend}}, rs)
    == Open.Got{M.Dep{name, as, entry.of(entry, fs), M.Git{Path.anchor(dir, url), to, tag, troot, tnar, False{}}},
      Open.dep.says(M.Dep{name, "", entry, M.Git{url, rev, tag, root, nar, vend}}, as, to),
      [Up.Laid{as, tnar, K.manifest_of(sums), K.texts(K.files_of(sums), files)}]} : Open.Res}

# LAW: and a tool's to that commit and its NAR hash
law tool_ask_resolved:
  for +dir: String
  for +name: String
  for +entry: String
  for +bin: String
  for +url: String
  for +rev: String
  for +tag: String
  for +root: String
  for +nar: String
  for +vend: Bool
  for +rs: List<&2, Up.Reply>
  for +to: String
  for +tt: String
  for +br: String
  for +tnar: String
  for open: {Open.tool.open(M.Git{url, rev, tag, root, nar, vend}) == True{} : Bool}
  for tip: {Up.follow(rs, Path.anchor(dir, url), ref(rev, tag)) == Up.At{to, tt, br} : Up.Tip}
  for weighed: {Up.weighed(rs, Up.Weigh{Path.anchor(dir, url), to}) == Up.Wd{tnar} : Up.Wd}
  for fits: {Book.tool.reads(dir, M.Git{url, rev, tag, root, nar, vend},
    M.Git{Path.anchor(dir, url), to, tag, M.root.or(root), tnar, False{}}) == True{} : Bool}
  {Open.tool.one(dir, M.Cli{name, entry, bin, M.Git{url, rev, tag, root, nar, vend}}, rs)
    == Open.Filled{M.Git{Path.anchor(dir, url), to, tag, M.root.or(root), tnar, False{}},
      Open.tool.says(M.Cli{name, entry, bin, M.Git{url, rev, tag, root, nar, vend}}, to)} : Open.Fill}

# LAW: whatever a dependency's ask is resolved to answers it
law found_answers:
  for +dir: String
  for +hub: String
  for +dep: M.Dep
  for +rs: List<&2, Up.Reply>
  for +rec: M.Dep
  for says: List<&2, String>
  for trees: List<&2, Up.Laid>
  for got: {Open.dep.one(dir, hub, dep, rs) == Open.Got{rec, says, trees} : Open.Res}
  {Book.dep.answers(dir, dep, rec) == True{} : Bool}

# LAW: and whatever a tool's is resolved to
law found_tool_reads:
  for +dir: String
  for +tool: M.Cli
  for +rs: List<&2, Up.Reply>
  for +pin: M.Source
  for says: List<&2, String>
  for got: {Open.tool.one(dir, tool, rs) == Open.Filled{pin, says} : Open.Fill}
  {Book.tool.reads(dir, M.tool.source(tool), pin) == True{} : Bool}

# LAW: a dependency that holds a pin is not resolved, and nobody is asked
# about it
law pinned_not_resolved:
  for +dir: String
  for +hub: String
  for +dep: M.Dep
  for +rs: List<&2, Up.Reply>
  for whole: {Book.dep.whole(dep) == True{} : Bool}
  {Open.dep.one(dir, hub, dep, rs) == Open.Idle{} : Open.Res}

# LAW: nor is a tool that holds one, or that names no tag and no commit
law pinned_tool_not_resolved:
  for +dir: String
  for +tool: M.Cli
  for +rs: List<&2, Up.Reply>
  for shut: {Open.tool.open(M.tool.source(tool)) == False{} : Bool}
  {Open.tool.one(dir, tool, rs) == Open.Kept{} : Open.Fill}

# LAW: with nothing open the lock is made from the ledger as it reads, and
# asks nobody anything for it
law closed_reads_as_is:
  for +book: Book.Book
  for +rs: List<&2, Up.Reply>
  for shut: {Open.closed(Book.asked(book)) == True{} : Bool}
  {Open.next(book, rs) == Up.plain(Book.read(book)) : Up.Next}

# LAW: a lock that goes on is made from a ledger with nothing open
law resolved_leaves_none_open:
  for +book: Book.Book
  for +rs: List<&2, Up.Reply>
  for go: {String.is_empty(Up.next.stop(Open.next(book, rs))) == True{} : Bool}
  {Open.closed(Up.next.model(Open.next(book, rs))) == True{} : Bool}

# LAW: in it, a dependency whose ask was open reads with what it was resolved
# to
law resolved_dep_reads:
  for +book: Book.Book
  for +rs: List<&2, Up.Reply>
  for +name: String
  for +rec: M.Dep
  for +says: List<&2, String>
  for +trees: List<&2, Up.Laid>
  for +open: {Open.closed(Book.asked(book)) == False{} : Bool}
  for +go: {String.is_empty(Up.next.stop(Open.next(book, rs))) == True{} : Bool}
  for +got: {Open.dep.one(Book.dir(book), M.hub_of(Book.asked(book)), M.dep(Book.asked(book), name), rs)
    == Open.Got{rec, says, trees} : Open.Res}
  {M.dep(Up.next.model(Open.next(book, rs)), name) == Book.dep.join(M.dep(Book.asked(book), name), rec) : M.Dep}

# LAW: and every other dependency as it did
law other_deps_stay:
  for +book: Book.Book
  for +rs: List<&2, Up.Reply>
  for +name: String
  for +once: {D1.once(M.parse(Book.text(book))) == True{} : Bool}
  for +go: {String.is_empty(Up.next.stop(Open.next(book, rs))) == True{} : Bool}
  for +whole: {Book.dep.whole(M.dep(Book.asked(book), name)) == True{} : Bool}
  {M.dep(Up.next.model(Open.next(book, rs)), name) == M.dep(Book.asked(book), name) : M.Dep}

# a tool with its source joined with the pin its ask was resolved to
def tool.with(tool: M.Cli, pin: M.Source) -> M.Cli:
  M.Cli{name, entry, bin, src} = tool
  M.Cli{name, entry, bin, Book.source.join(src, pin)}

# LAW: a tool whose ask was open reads with its pin
law resolved_tool_reads:
  for +book: Book.Book
  for +rs: List<&2, Up.Reply>
  for +name: String
  for +pin: M.Source
  for +says: List<&2, String>
  for +open: {Open.closed(Book.asked(book)) == False{} : Bool}
  for +go: {String.is_empty(Up.next.stop(Open.next(book, rs))) == True{} : Bool}
  for +got: {Open.tool.one(Book.dir(book), M.tool.find(M.tools_of(Book.asked(book)), name), rs)
    == Open.Filled{pin, says} : Open.Fill}
  {M.tool.find(M.tools_of(Up.next.model(Open.next(book, rs))), name)
    == tool.with(M.tool.find(M.tools_of(Book.asked(book)), name), pin) : M.Cli}

# LAW: and every other tool as it did
law other_tools_stay:
  for +book: Book.Book
  for +rs: List<&2, Up.Reply>
  for +name: String
  for +once: {D1.once(M.parse(Book.text(book))) == True{} : Bool}
  for +go: {String.is_empty(Up.next.stop(Open.next(book, rs))) == True{} : Bool}
  for +shut: {Open.tool.open(M.tool.source(M.tool.find(M.tools_of(Book.asked(book)), name))) == False{} : Bool}
  {M.tool.find(M.tools_of(Up.next.model(Open.next(book, rs))), name)
    == M.tool.find(M.tools_of(Book.asked(book)), name) : M.Cli}
