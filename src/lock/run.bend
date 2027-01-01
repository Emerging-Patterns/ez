# lock/run: the interpreter for `ez lock`. It reads the ledger and the
# committed sources, no further than a lock needs them (lock/front.bend), into
# a World, then loops: it asks the planner (lock/plan.bend) what is still
# open, answers each question by IO, and adds the answers to the World, with
# what was worked out from each (lock/heard.bend), until nothing is left to
# ask. Then it runs the planner's plan. It decides nothing: which packages to
# read, whether their bytes are the ones the ledger names, where an upgrade
# moves a pin, and what is written are the planner's. That it reads and
# executes faithfully is trusted in ez/app.bend. A hub package is read from
# its tree under BEND_LIB when `H.laid` says that tree answers for the hub,
# and fetched otherwise. It answers a name's question by asking the hub once,
# and the lock's by reading ez.lock.toml. Under `--upgrade` it also answers
# the upgrade's questions (lock/up.bend): what git prints for refs, the
# default branch and tags, ancestry, checkouts at a rev, the hub's manifest
# for a moved hash, `.gitignore`, and the project's sources. A new checkout's
# package is walked from its entry here, by `K.pkg_of`, which is interpreter
# code trusted in ez/app.bend until `ez add` is converted.
import Base
import snap@1.7.0.0/main.bend as R
import ../io/file.bend as F
import ../relock/relock.bend as Relock
import ../hub/hub.bend as Web
import ../hub/get.bend as Net
import ../git/git.bend as Git
import ../git/exec.bend as GX
import ../pkg/pkg.bend as K
import ../pkg/path.bend as P
import ../share/args.bend as Args
import ../share/say.bend as Say
import ../share/spin.bend as Spin
import ./lock.bend as L
import ./world.bend as W
import ./along.bend as Al
import ./book.bend as Book
import ./up.bend as Up
import ./plan.bend as Plan
import ./heard.bend as H
import ./front.bend as Front
import ../ledger/keep.bend as Keep
import ../ws/run.bend as WsRun
import ../ws/unserved.bend as Unserved
import ../ws/up.bend as WsUp
import ../ws/joint.bend as J
import ../versions/said.bend as Said

# ---------------------------------------------------------------------------
# the World's first fields

# an environment variable's text; unset, ""
def env.text(res: Result<&1, &1, U32 & String, String>) -> String:
  match res:
    case Fail{_e}:
      ""
    case Done{s}:
      s

# where packages live, which is with the project rather than in ~/.bend/lib
def lib.or(+dir: String) -> String:
  Bool.pick(String, String.is_empty(dir), ".ez/lib", dir)

# the BEND_LIB this project pins
def bend.lib() -> IO(String):
  do IO<String>:
    r : Result<&1, &1, U32 & String, String> <- IO.get_env("BEND_LIB")
    return lib.or(String.trim(env.text(r)))

# every listed path, read
def read.all(ps: List<&2, String>) -> IO(List<&2, W.Source>):
  match ps:
    case []:
      IO.pure(List<&2, W.Source>, [])
    case +h <> t:
      do IO<List<&2, W.Source>>:
        m : Maybe<&2, String> <- F.read(h)
        rest : List<&2, W.Source> <- read.all(t)
        return W.Source{h, F.text_of(m)} <> rest

# what git listed, or why it could not
def listed(  # noqa: L001 IO: answers the planner's questions (trusted in src/ez/app.bend)
  ok: Bool,
  +text: String
) -> IO(W.Listing):
  match ok:
    case True{}:
      do IO<W.Listing>:
        fs : List<&2, W.Source> <- read.all(Args.nonempty(String.lines(text)))
        return W.Listed{fs}
    case False{}:
      IO.pure(W.Listing, W.Unlisted{
        "ez: ez lock reads the .bend files git tracks, and git could not list them: " ++
          String.trim(text)})

# every `.bend` file git tracks under the current directory, with its text.
# Untracked files are not a clone's, so they are not the lock's.
def read.listing() -> IO(W.Listing):
  do IO<W.Listing>:
    +out : String <- R.exec(["git", "-c", "core.quotepath=off", "ls-files",
      "--", "*.bend"])
    listed(R.ok(out), R.text(out))

# every file git tracks under the current directory that a package's walk may
# take, with its text: the `.bend` files, and those taken along beside them
def read.packaged() -> IO(W.Listing):
  do IO<W.Listing>:
    +out : String <- R.exec(List.append(&2, String,
      ["git", "-c", "core.quotepath=off", "ls-files", "--", "*.bend"], K.along.paths()))
    listed(R.ok(out), R.text(out))

# a source's front when it holds the whole header, or what a longer read gives
def front.or(ended: Bool, front: String, longer: Unit -> IO(String)) -> IO(String):
  match ended:
    case True{}:
      IO.pure(String, front)
    case False{}:
      longer(Unit{})

# how many bytes of a source are read, and how many the next time when its
# header does not end in them, before the whole file is
def front.sizes() -> List<&2, U32>:
  [2048, 8192]

# a source read to the end of its header at least
def read.front(+at: String, sizes: List<&2, U32>) -> IO(String):
  match sizes:
    case []:
      do IO<String>:
        m : Maybe<&2, String> <- F.read(at)
        return F.text_of(m)
    case n <> t:
      do IO<String>:
        +front : String <- F.front(at, n)
        front.or(Front.ended(front), front, _u => read.front(at, t))

# a listed path's source, read so, in front of the rest, when a lock takes
# anything from it. A committed package's is not read. One that imports no
# package is let go before the next is read, so the texts are never all held.
def fronts.put(vendored: Bool, +at: String, rest: IO(List<&2, W.Source>)) -> IO(List<&2, W.Source>):
  match vendored:
    case True{}:
      rest
    case False{}:
      do IO<List<&2, W.Source>>:
        text : String <- read.front(at, front.sizes())
        kept : List<&2, W.Source> <- IO.pure(List<&2, W.Source>, Front.kept(W.Source{at, text}))
        ss : List<&2, W.Source> <- rest
        return List.append(&2, W.Source, kept, ss)

# every listed path's source, read so
def fronts.all(ps: List<&2, String>) -> IO(List<&2, W.Source>):
  match ps:
    case []:
      IO.pure(List<&2, W.Source>, [])
    case +h <> t:
      fronts.put(Front.vendored(h), h, fronts.all(t))

# what git listed, each source read as far as a plain lock needs it
def fronts.listed(ok: Bool, +text: String) -> IO(W.Listing):
  match ok:
    case True{}:
      do IO<W.Listing>:
        fs : List<&2, W.Source> <- fronts.all(Args.nonempty(String.lines(text)))
        return W.Listed{fs}
    case False{}:
      listed(False{}, text)

# every `.bend` file git tracks, as `read.listing` lists them, or, when
# `fronts` says a lock needs no more, only the ones that import a package,
# each read to the end of its header at least
def read.sources(fronts: Bool) -> IO(W.Listing):
  match fronts:
    case True{}:
      do IO<W.Listing>:
        +out : String <- R.exec(["git", "-c", "core.quotepath=off", "ls-files",
          "--", "*.bend"])
        fronts.listed(R.ok(out), R.text(out))
    case False{}:
      read.listing()

# ---------------------------------------------------------------------------
# answering one question

# An answer comes in two steps, so that what the hub is asked for in a round
# is on its way at once (hub/get.bend, `fetch.line`). The first step puts the
# request on its way, and the second waits for it. The second steps run in
# the order the questions were given, so what a person is told, and the
# answers, are in that order whichever arrives first. A question for git or
# for the disk is answered whole in its second step.

# an answer that is on its way, waited for under the line that names it
def answer.arriving(-A: Type, +msg: String, +ch: Chan(A)) -> IO(A):
  do IO<A>:
    +s : Say.Spin <- Spin.hold(msg)
    a : A <- IO.join(A, ch)
    Spin.done(s)
    return a

# a request put on its way
def answer.away(-A: Type, +msg: String, act: IO(A)) -> IO(IO(A)):
  do IO<IO(A)>:
    ch : Chan(A) <- IO.fork(A, act)
    return answer.arriving(A, msg, ch)

# every file of a hub package, fetched and checked against its sum
def hub.all(+line: Net.Line, +hub: String, +hash: String, fs: List<&2, K.Item>) -> IO(List<&2, Web.Got>):
  match fs:
    case []:
      IO.pure(List<&2, Web.Got>, [])
    case +h <> t:
      do IO<List<&2, Web.Got>>:
        ch : Chan(Web.Got) <- IO.fork(Web.Got,
          Net.fetch.in(line, L.url_of(hub, hash, K.file.at(h)), K.file.sum(h)))
        rest : List<&2, Web.Got> <- hub.all(line, hub, hash, t)
        g : Web.Got <- IO.join(Web.Got, ch)
        return g <> rest

# a hub package's files, once its manifest arrived
def hub.got(got: Web.Got, +line: Net.Line, +hub: String, +hash: String) -> IO(W.Answer):
  match got:
    case Web.Miss{why}:
      IO.pure(W.Answer, W.Miss{why})
    case Web.Have{+body}:
      do IO<W.Answer>:
        gs : List<&2, Web.Got> <- hub.all(line, hub, hash, L.manifest.files(String.lines(body)))
        return W.got.all(W.Served{False{}}, body, gs, [])

# a hub package, served by the hub: its manifest, then every file it names
def answer.hub(+line: Net.Line, +hub: String, +hash: String) -> IO(W.Answer):
  do IO<W.Answer>:
    g : Web.Got <- Net.fetch.in(line, L.url_of(hub, hash, "manifest"), L.want(hash))
    hub.got(g, line, hub, hash)

# every file a tree's manifest names, read from beside it. A file that is not
# there reads as "", which does not hash to its sum.
def disk.all(+dir: String, fs: List<&2, K.Item>) -> IO(List<&2, String>):
  match fs:
    case []:
      IO.pure(List<&2, String>, [])
    case +h <> t:
      do IO<List<&2, String>>:
        m : Maybe<&2, String> <- F.read(P.join(dir, K.file.at(h)))
        rest : List<&2, String> <- disk.all(dir, t)
        return F.text_of(m) <> rest

# the manifest beside a tree, or, for one that has none, the one the lock
# records for it when the files there are the package's (`W.bare`)
def manifest.or(got: Maybe<&2, String>, +dir: String, +hash: String) -> IO(Maybe<&2, String>):
  match got:
    case Some{text}:
      IO.pure(Maybe<&2, String>, Some{text})
    case None{}:
      do IO<Maybe<&2, String>>:
        lock : Maybe<&2, String> <- F.read(W.lockfile())
        +text : String <- IO.pure(String, F.text_of(lock))
        ss : List<&2, String> <- disk.all(dir, L.manifest.files(String.lines(W.recorded(text, hash))))
        return W.bare(text, hash, ss)

# a package's manifest under BEND_LIB. ez lays one beside the files, and bend,
# which lays the packages it fetches itself, does not.
def manifest.at(+lib: String, +hash: String) -> IO(Maybe<&2, String>):
  +dir = lib ++ "/" ++ hash
  do IO<Maybe<&2, String>>:
    m : Maybe<&2, String> <- F.read(dir ++ "/manifest")
    manifest.or(m, dir, hash)

def answer.waited(+ask: W.Ask, wait: IO(W.Answer)) -> IO(H.Heard):
  do IO<H.Heard>:
    a : W.Answer <- wait
    return H.of(W.Reply{ask, a})

# an answer as it was heard, nothing worked out from it
def answer.plain(+ask: W.Ask, a: IO(IO(W.Answer))) -> IO(IO(H.Heard)):
  do IO<IO(H.Heard)>:
    wait : IO(W.Answer) <- a
    return answer.waited(ask, wait)

# the lock being rewritten, "" when there is none
def held.read() -> IO(H.Held):
  do IO<H.Held>:
    lock : Maybe<&2, String> <- F.read(W.lockfile())
    return H.hold(F.text_of(lock))

# and when it was read already, that one
def held.or(held: Maybe<&2, H.Held>) -> IO(H.Held):
  match held:
    case Some{lock}:
      IO.pure(H.Held, lock)
    case None{}:
      held.read()

# a hub package, from the tree under BEND_LIB when it answers for the hub, and
# from the hub when it does not
def hub.pick(laid: Maybe<&2, H.Heard>, +line: Net.Line, +hub: String, +ask: W.Ask) -> IO(IO(H.Heard)):
  match laid:
    case Some{heard}:
      IO.pure(IO(H.Heard), IO.pure(H.Heard, heard))
    case None{}:
      +hash = W.ask.hash(ask)
      answer.plain(ask, answer.away(W.Answer, Say.dep.hub(hash), answer.hub(line, hub, hash)))

# a hub package's tree under BEND_LIB, put to `H.laid` with the lock being
# rewritten; one that is not there is asked of the hub
def hub.seen(
  got: Maybe<&2, String>,
  +lib: String,
  +line: Net.Line,
  held: Maybe<&2, H.Held>,
  +hub: String,
  +ask: W.Ask
) -> IO(IO(H.Heard)):
  match got:
    case None{}:
      hub.pick(None{}, line, hub, ask)
    case Some{+manifest}:
      do IO<IO(H.Heard)>:
        lock : H.Held <- held.or(held)
        ss : List<&2, String> <- disk.all(lib ++ "/" ++ W.ask.hash(ask), L.manifest.files(String.lines(manifest)))
        hub.pick(H.laid(lock, hub, ask, manifest, ss), line, hub, ask)

# a hub package
def answer.laid(
  +lib: String,
  +line: Net.Line,
  held: Maybe<&2, H.Held>,
  +hub: String,
  +ask: W.Ask
) -> IO(IO(H.Heard)):
  do IO<IO(H.Heard)>:
    m : Maybe<&2, String> <- manifest.at(lib, W.ask.hash(ask))
    hub.seen(m, lib, line, held, hub, ask)

# a tree under BEND_LIB, as it is
def answer.lib(+dir: String, +manifest: String) -> IO(W.Answer):
  do IO<W.Answer>:
    ss : List<&2, String> <- disk.all(dir, L.manifest.files(String.lines(manifest)))
    return W.Got{W.Lib{}, manifest, ss}

# a checkout that could not be made or read is removed, and the question is
# answered with why
def clone.miss(+work: String, +why: String) -> IO(W.Answer):
  do IO<W.Answer>:
    _rm : String <- R.exec(["rm", "-rf", work])
    return W.Miss{why}

# a command of a clone that worked goes on with the clone; one that failed
# ends it
def clone.ran(ok: Bool, +work: String, +why: String, go: Unit -> IO(W.Answer)) -> IO(W.Answer):
  match ok:
    case True{}:
      go(Unit{})
    case False{}:
      clone.miss(work, why)

# one git command of a clone, and the rest of the clone when it worked
def clone.run(+work: String, what: String, args: List<&2, String>, go: Unit -> IO(W.Answer)) -> IO(W.Answer):
  do IO<W.Answer>:
    +out : String <- R.exec(args)
    clone.ran(R.ok(out), work, "ez: git " ++ what ++ ": " ++ R.text(out), go)

# the checkout's package, walked from its entry the way `ez add` walked it
def clone.walk(+work: String, +entry: String, +nar: String) -> IO(W.Answer):
  do IO<W.Answer>:
    +p : K.Pkg <- K.pkg_in(work, entry)
    +fs : List<&2, K.Item> <- IO.pure(List<&2, K.Item>, K.pkg.files(p))
    ss : List<&2, String> <- disk.all(K.pkg.root(p), fs)
    _rm : String <- R.exec(["rm", "-rf", work])
    return W.Got{W.Clone{nar}, K.manifest_of(fs), ss}

# the entry has to be in the checkout for there to be a package to walk
def clone.entry(ok: Bool, +work: String, +entry: String, +url: String, +rev: String, +nar: String) -> IO(W.Answer):
  match ok:
    case True{}:
      clone.walk(work, entry, nar)
    case False{}:
      clone.miss(work, "ez: " ++ entry ++ " is not in " ++ url ++ " at " ++ rev)

# the checkout, weighed and walked
def clone.weigh(+work: String, +url: String, +rev: String, +entry: String) -> IO(W.Answer):
  do IO<W.Answer>:
    _dg : String <- R.exec(["rm", "-rf", work ++ "/.git"])
    +s : Say.Spin <- Spin.hold(Say.hashing(rev))
    +nar : String <- GX.nar(work)
    Spin.done(s)
    +ck : String <- R.exec(["test", "-f", P.join(work, entry)])
    clone.entry(R.ok(ck), work, entry, url, rev, nar)

# a git package whose tree is not under BEND_LIB: a shallow clone at the rev
# the ledger pins, the way `ez add` and `ez fetch` clone, from the source the
# question names, which the planner anchored at the project root. Nothing is
# laid here; the plan lays the tree once it has checked it.
def answer.clone(+lib: String, +hash: String, +url: String, +rev: String, +entry: String) -> IO(W.Answer):
  +work = lib ++ "/.work-" ++ hash
  do IO<W.Answer>:
    _rm : String <- R.exec(["rm", "-rf", work])
    _mk : String <- R.exec(["mkdir", "-p", work])
    +s : Say.Spin <- Spin.hold(Say.dep.git(Say.label(hash, entry), url))
    a : W.Answer <- clone.run(work, "init", ["git", "init", "-q", work], _u =>
      clone.run(work, "fetch", ["git", "-C", work, "fetch", "-q", "--depth", "1", url, rev], _v =>
        clone.run(work, "checkout", ["git", "-C", work, "checkout", "-q", rev], _w =>
          clone.weigh(work, url, rev, entry))))
    Spin.done(s)
    return a

# a tree already under BEND_LIB is read; a missing one is cloned
def git.seen(
  got: Maybe<&2, String>,
  +lib: String,
  +hash: String,
  +url: String,
  +rev: String,
  +entry: String
) -> IO(W.Answer):
  match got:
    case Some{text}:
      answer.lib(lib ++ "/" ++ hash, text)
    case None{}:
      answer.clone(lib, hash, url, rev, entry)

# a git package
def answer.git(+lib: String, +hash: String, +url: String, +rev: String, +entry: String) -> IO(W.Answer):
  do IO<W.Answer>:
    m : Maybe<&2, String> <- manifest.at(lib, hash)
    git.seen(m, lib, hash, url, rev, entry)

# a package, from where its source says. `ask` is the question.
def answer.pkg(
  +lib: String,
  +line: Net.Line,
  held: Maybe<&2, H.Held>,
  src: L.Src,
  +hub: String,
  +ask: W.Ask
) -> IO(IO(H.Heard)):
  match src:
    case L.Hub{}:
      answer.laid(lib, line, held, hub, ask)
    case L.Git{url, rev, entry, _root, _nar, _tag}:
      answer.plain(ask, IO.pure(IO(W.Answer), answer.git(lib, W.ask.hash(ask), url, rev, entry)))
    case L.Member{path, _entry}:
      answer.plain(ask, IO.pure(IO(W.Answer),
        IO.pure(W.Answer, W.Miss{"ez: the workspace member at " ++ path ++ " was not walked"})))

# a name, asked of the hub once: `GET <hub>/name/<nv>`
def answer.name(+line: Net.Line, +hub: String, +nv: String) -> IO(W.Answer):
  do IO<W.Answer>:
    g : Web.Got <- Net.fetch.in(line, hub ++ "/name/" ++ nv, "")
    return W.got.said(g)

# the lock being rewritten, as a question's answer
def answer.lock(held: Maybe<&2, H.Held>) -> IO(H.Heard):
  do IO<H.Heard>:
    lock : H.Held <- held.or(held)
    return H.lock(W.Lock{}, lock)

# one question, answered in its two steps. `held` is the lock being
# rewritten, once a round has read it.
def answer.heard(
  +lib: String,
  +line: Net.Line,
  held: Maybe<&2, H.Held>,
  ask: W.Ask
) -> IO(IO(H.Heard)):
  match ask:
    case W.Pkg{hash, +src, +hub}:
      answer.pkg(lib, line, held, src, hub, W.Pkg{hash, src, hub})
    case W.Name{+nv, +hub}:
      answer.plain(W.Name{nv, hub}, answer.away(W.Answer, Say.dep.hub(nv), answer.name(line, hub, nv)))
    case W.Lock{}:
      IO.pure(IO(H.Heard), answer.lock(held))

def answer.of(rp: W.Reply) -> W.Answer:
  W.Reply{_ask, answer} = rp
  answer

def answer.wait(wait: IO(H.Heard)) -> IO(W.Answer):
  do IO<W.Answer>:
    h : H.Heard <- wait
    return answer.of(H.reply(h))

# one question, over the lock as it is
def answer(  # noqa: L001 IO: answers the planner's questions (trusted in src/ez/app.bend)
  +lib: String,
  +line: Net.Line,
  ask: W.Ask
) -> IO(IO(W.Answer)):
  do IO<IO(W.Answer)>:
    h : IO(H.Heard) <- answer.heard(lib, line, None{}, ask)
    return answer.wait(h)

# a question's answer, then the rest's
def heard.then(a: IO(H.Heard), rest: IO(List<&2, H.Heard>)) -> IO(List<&2, H.Heard>):
  do IO<List<&2, H.Heard>>:
    x : H.Heard <- a
    xs : List<&2, H.Heard> <- rest
    return x <> xs

# every question on its way, and then every answer
def answer.each(
  +lib: String,
  +line: Net.Line,
  +held: Maybe<&2, H.Held>,
  asks: List<&2, W.Ask>
) -> IO(IO(List<&2, H.Heard>)):
  match asks:
    case []:
      IO.pure(IO(List<&2, H.Heard>), IO.pure(List<&2, H.Heard>, []))
    case h <> t:
      do IO<IO(List<&2, H.Heard>)>:
        a : IO(H.Heard) <- answer.heard(lib, line, held, h)
        rest : IO(List<&2, H.Heard>) <- answer.each(lib, line, held, t)
        return heard.then(a, rest)

# every question of a round, answered
def answer.round(
  +lib: String,
  +line: Net.Line,
  +held: Maybe<&2, H.Held>,
  asks: List<&2, W.Ask>
) -> IO(List<&2, H.Heard>):
  do IO<List<&2, H.Heard>>:
    go : IO(List<&2, H.Heard>) <- answer.each(lib, line, held, asks)
    go

# every question, answered over the lock as it is
def answer.all(+lib: String, +line: Net.Line, asks: List<&2, W.Ask>) -> IO(List<&2, W.Reply>):
  match asks:
    case []:
      IO.pure(List<&2, W.Reply>, [])
    case h <> t:
      do IO<List<&2, W.Reply>>:
        held : H.Held <- held.read()
        hs : List<&2, H.Heard> <- answer.round(lib, line, Some{held}, h <> t)
        return H.replies(hs)

# ---------------------------------------------------------------------------
# answering the upgrade's questions

# what git printed, and whether it succeeded, kept as it was
def git.said(+what: String, args: List<&2, String>) -> IO(Up.Answer):
  do IO<Up.Answer>:
    +s : Say.Spin <- Spin.hold(what)
    +out : String <- R.exec(args)
    Spin.done(s)
    return Up.Printed{R.ok(out), R.text(out)}

# The upgrade's questions, and `ez add`'s and `ez fetch`'s, name the source
# as git is to read it, anchored at the project by their planners
# (`Up.anchor`, `P.Query`), so each is handed to git as it is.

# the refs a ref could name: a tag, its peeled form, and a branch, all at
# once, because which of them exists is the question
def answer.refs(+url: String, +ref: String) -> IO(Up.Answer):
  git.said(Say.resolving.at(url), ["git", "ls-remote", url, "refs/tags/" ++ ref,
    "refs/tags/" ++ ref ++ "^{}", "refs/heads/" ++ ref])

# HEAD on the remote, with the branch it is a symref to
def answer.head(+url: String) -> IO(Up.Answer):
  git.said(Say.resolving.at(url), ["git", "ls-remote", "--symref", url, "HEAD"])

# every tag on the remote
def answer.tags(+url: String) -> IO(Up.Answer):
  git.said(Say.resolving.at(url), ["git", "ls-remote", "--tags", url])

# whether `tip` descends from `pin`, asked of a blobless bare clone
def answer.above(+lib: String, +url: String, +pin: String, +tip: String) -> IO(Up.Answer):
  do IO<Up.Answer>:
    yes : Bool <- GX.descendant.at(lib ++ "/.work-above", url, pin, tip)
    return Up.Onward{yes}

# the checkout's package, walked from its entry the way `ez add` walks it, with
# the directory its paths are written from, against the repo
def tree.walk(+work: String, +at: String, +nar: String) -> IO(Up.Answer):
  do IO<Up.Answer>:
    +p : K.Pkg <- K.pkg_in(work, at)
    +fs : List<&2, K.Item> <- IO.pure(List<&2, K.Item>, K.pkg.files(p))
    ss : List<&2, String> <- disk.all(K.pkg.root(p), fs)
    +rt : String <- IO.pure(String, Git.root.rel(P.join(work, at), K.pkg.root(p), at))
    _rm : String <- R.exec(["rm", "-rf", work])
    return Up.Checkout{nar, rt, K.manifest_of(fs), ss}

# the entry has to be in the checkout for there to be a package to walk
def tree.entry(ok: Bool, +work: String, +at: String, +url: String, +rev: String, +nar: String) -> IO(Up.Answer):
  match ok:
    case True{}:
      tree.walk(work, at, nar)
    case False{}:
      do IO<Up.Answer>:
        _rm : String <- R.exec(["rm", "-rf", work])
        return Up.Miss{"ez: " ++ at ++ " is not in " ++ url ++ " at " ++ rev}

# a checkout at a rev: cloned, its `.git` removed, weighed, and walked. An
# entry that was not recorded is read from the checkout. Nothing is laid and
# nothing is noted: a tree the upgrade moves to is laid by the plan, once the
# upgrade and the lock both succeed.
def answer.tree(+lib: String, +url: String, +rev: String, +entry: String) -> IO(Up.Answer):
  +work = lib ++ "/.work-" ++ rev
  do IO<Up.Answer>:
    _rm : String <- R.exec(["rm", "-rf", work])
    _mk : String <- R.exec(["mkdir", "-p", work])
    GX.clone(work, url, rev)
    +at : String <- Git.entry.for(Bool.not(String.is_empty(entry)), entry, work)
    _dg : String <- R.exec(["rm", "-rf", work ++ "/.git"])
    +s : Say.Spin <- Spin.hold(Say.hashing(rev))
    +nar : String <- GX.nar(work)
    Spin.done(s)
    +ck : String <- R.exec(["test", "-f", P.join(work, at)])
    tree.entry(R.ok(ck), work, at, url, rev, nar)

# a commit's NAR hash, for a tool
def answer.weigh(+url: String, +rev: String) -> IO(Up.Answer):
  do IO<Up.Answer>:
    +nar : String <- GX.weigh(url, rev)
    return Up.Weighed{nar}

# the hub's manifest for a hash a dependency moved to
def answer.hubhas(+line: Net.Line, +hub: String, +hash: String) -> IO(Up.Answer):
  do IO<Up.Answer>:
    g : Web.Got <- Net.fetch.in(line, L.url_of(hub, hash, "manifest"), L.want(hash))
    return Up.HubSaid{g}

# what the hub said a name names, as it was said
def hubname.of(got: Web.Got) -> Up.Answer:
  match got:
    case Web.Miss{why}:
      Up.Miss{why}
    case Web.Have{body}:
      Up.Plain{body}

# the hash the hub gives a name
def answer.hubname(+line: Net.Line, +hub: String, +nv: String) -> IO(Up.Answer):
  do IO<Up.Answer>:
    g : Web.Got <- Net.fetch.in(line, hub ++ "/name/" ++ nv, "")
    return hubname.of(g)

# the ignore file, "" when it is missing
def answer.ignore() -> IO(Up.Answer):
  do IO<Up.Answer>:
    m : Maybe<&2, String> <- F.read(".gitignore")
    return Up.Plain{F.text_of(m)}

# one source in front of the rest, or the first that could not be read
def found.put(got: Maybe<&2, String>, +at: String, rest: Up.Answer) -> Up.Answer:
  match got:
    case None{}:
      Up.Miss{"ez: " ++ at ++ " could not be read"}
    case Some{text}:
      match rest:
        case Up.Files{fs}:
          Up.Files{Up.Found{at, text} <> fs}
        case _:
          rest

# every listed source, read
def found.all(ps: List<&2, String>) -> IO(Up.Answer):
  match ps:
    case []:
      IO.pure(Up.Answer, Up.Files{[]})
    case +h <> t:
      do IO<Up.Answer>:
        m : Maybe<&2, String> <- F.read(h)
        rest : Up.Answer <- found.all(t)
        return found.put(m, h, rest)

def found.listed(ok: Bool, +text: String) -> IO(Up.Answer):
  match ok:
    case True{}:
      found.all(Args.nonempty(String.lines(text)))
    case False{}:
      IO.pure(Up.Answer, Up.Miss{"ez: could not list sources: " ++ String.trim(text)})

# every Bend source of the project. Vendored trees and the gate's shadow live
# under .ez, and a checkout's .git is not source, so neither is rewritten.
def answer.sources() -> IO(Up.Answer):
  do IO<Up.Answer>:
    +out : String <- R.exec(["find", ".", "-name", "*.bend",
      "-not", "-path", "*/.ez/*", "-not", "-path", "*/.git/*"])
    found.listed(R.ok(out), R.text(out))

# the committed sources, as the lock reads them, as an answer
def committed.of(fs: List<&2, W.Source>) -> List<&2, Up.Found>:
  match fs:
    case []:
      []
    case W.Source{at, text} <> t:
      Up.Found{at, text} <> committed.of(t)

def committed.listed(listing: W.Listing) -> Up.Answer:
  match listing:
    case W.Listed{fs}:
      Up.Files{committed.of(fs)}
    case W.Unlisted{why}:
      Up.Miss{why}

# every `.bend` file git tracks: the listing the lock is made from
def answer.committed() -> IO(Up.Answer):
  do IO<Up.Answer>:
    got : W.Listing <- read.listing()
    return committed.listed(got)

# a checkout `ez add` walks, which could not be made or read: removed, and
# the question answered with why
def whole.miss(+work: String, +why: String) -> IO(Up.Answer):
  do IO<Up.Answer>:
    _rm : String <- R.exec(["rm", "-rf", work])
    return Up.Miss{why}

# a command of the checkout that worked goes on with it; one that failed ends
# it
def whole.ran(ok: Bool, +work: String, +why: String, go: Unit -> IO(Up.Answer)) -> IO(Up.Answer):
  match ok:
    case True{}:
      go(Unit{})
    case False{}:
      whole.miss(work, why)

# one git command of the checkout, and the rest of it when it worked
def whole.run(+work: String, what: String, args: List<&2, String>, go: Unit -> IO(Up.Answer)) -> IO(Up.Answer):
  do IO<Up.Answer>:
    +out : String <- R.exec(args)
    whole.ran(R.ok(out), work, "ez: git " ++ what ++ ": " ++ String.trim(R.text(out)), go)

# a file read, in front of the rest
def whole.put(got: Maybe<&2, String>, +at: String, rest: List<&2, K.Source>) -> List<&2, K.Source>:
  match got:
    case None{}:
      rest
    case Some{text}:
      K.Source{at, text} <> rest

# every listed file of the checkout, read, with its path from the checkout's
# top. One that cannot be read as text, such as a link to a directory, is
# left out, as the walk would find it missing.
def whole.read(+work: String, ps: List<&2, String>) -> IO(List<&2, K.Source>):
  match ps:
    case []:
      IO.pure(List<&2, K.Source>, [])
    case +h <> t:
      do IO<List<&2, K.Source>>:
        m : Maybe<&2, String> <- F.read(h)
        rest : List<&2, K.Source> <- whole.read(work, t)
        return whole.put(m, String.drop(h, (1n + String.length(work) : Nat)), rest)

# the checkout, its `.git` removed, weighed, and every file of it read; then
# removed. Nothing is laid: `ez add` lays the tree from its plan.
# the files of a checkout, read, once `find` has listed them. A listing that
# failed is refused rather than read: `find` writes what it could not reach
# to stderr, which snap answers beside the paths (SNAP-ANS-4), and such a
# line is no path of the package.
def whole.listed(ok: Bool, +work: String, +nar: String, +text: String) -> IO(Up.Answer):
  match ok:
    case True{}:
      do IO<Up.Answer>:
        fs : List<&2, K.Source> <- whole.read(work, Args.nonempty(String.lines(text)))
        _rm : String <- R.exec(["rm", "-rf", work])
        return Up.Cloned{nar, fs}
    case False{}:
      do IO<Up.Answer>:
        _rm : String <- R.exec(["rm", "-rf", work])
        return Up.Miss{"ez: could not list the checkout: " ++ String.trim(text)}

def whole.weigh(+work: String, +rev: String) -> IO(Up.Answer):
  do IO<Up.Answer>:
    _dg : String <- R.exec(["rm", "-rf", work ++ "/.git"])
    +s : Say.Spin <- Spin.hold(Say.hashing(rev))
    +nar : String <- GX.nar(work)
    Spin.done(s)
    +out : String <- R.exec(["find", work, "(", "-type", "f", "-o", "-type", "l", ")"])
    whole.listed(R.ok(out), work, nar, R.text(out))

# a scratch directory made, or why it could not be
def whole.dir(ok: Bool, +work: String, +url: String, +rev: String) -> IO(Up.Answer):
  match ok:
    case False{}:
      IO.pure(Up.Answer, Up.Miss{"ez: no scratch directory to clone into: " ++ work})
    case True{}:
      do IO<Up.Answer>:
        +s : Say.Spin <- Spin.hold(Say.git.fetch(url))
        a : Up.Answer <- whole.run(work, "init", ["git", "init", "-q", work], _u =>
          whole.run(work, "fetch", ["git", "-C", work, "fetch", "-q", "--depth", "1", url, rev], _v =>
            whole.run(work, "checkout", ["git", "-C", work, "checkout", "-q", rev], _w =>
              whole.weigh(work, rev))))
        Spin.done(s)
        return a

# a checkout at a rev for `ez add`: a shallow clone into a scratch directory
# outside the project and BEND_LIB, weighed, and every file's text read, so
# the planner walks the package itself. The scratch directory is removed
# whether or not the clone worked, so a refused add leaves no trace.
def answer.whole(+url: String, +rev: String) -> IO(Up.Answer):
  do IO<Up.Answer>:
    +tmp : String <- R.exec(["mktemp", "-d"])
    whole.dir(R.ok(tmp), String.trim(R.text(tmp)), url, rev)

# one of the upgrade's questions, answered in its two steps
def answer.up(+lib: String, +line: Net.Line, ask: Up.Ask) -> IO(IO(Up.Answer)):
  match ask:
    case Up.HubHas{+hub, +hash}:
      do IO<IO(Up.Answer)>:
        ch : Chan(Up.Answer) <- IO.fork(Up.Answer, answer.hubhas(line, hub, hash))
        return IO.join(Up.Answer, ch)
    case Up.HubName{+hub, +nv}:
      answer.away(Up.Answer, Say.dep.hub(nv), answer.hubname(line, hub, nv))
    case Up.Refs{url, ref}:
      IO.pure(IO(Up.Answer), answer.refs(url, ref))
    case Up.Head{url}:
      IO.pure(IO(Up.Answer), answer.head(url))
    case Up.Tags{url}:
      IO.pure(IO(Up.Answer), answer.tags(url))
    case Up.Above{url, pin, tip}:
      IO.pure(IO(Up.Answer), answer.above(lib, url, pin, tip))
    case Up.Tree{url, rev, entry}:
      IO.pure(IO(Up.Answer), answer.tree(lib, url, rev, entry))
    case Up.Weigh{url, rev}:
      IO.pure(IO(Up.Answer), answer.weigh(url, rev))
    case Up.Ignore{}:
      IO.pure(IO(Up.Answer), answer.ignore())
    case Up.Sources{}:
      IO.pure(IO(Up.Answer), answer.sources())
    case Up.Committed{}:
      IO.pure(IO(Up.Answer), answer.committed())
    case Up.Clone{url, rev}:
      IO.pure(IO(Up.Answer), answer.whole(url, rev))

# a question's answer, then the rest's
def up.then(+ask: Up.Ask, a: IO(Up.Answer), rest: IO(List<&2, Up.Reply>)) -> IO(List<&2, Up.Reply>):
  do IO<List<&2, Up.Reply>>:
    x : Up.Answer <- a
    xs : List<&2, Up.Reply> <- rest
    return Up.Reply{ask, x} <> xs

# every query of the lock's upgrade: git is asked the question as the planner
# anchored it, and the answer is recorded under the question the upgrade
# looks it up by
def query.each(+lib: String, +line: Net.Line, qs: List<&2, Plan.Query>) -> IO(IO(List<&2, Up.Reply>)):
  match qs:
    case []:
      IO.pure(IO(List<&2, Up.Reply>), IO.pure(List<&2, Up.Reply>, []))
    case Plan.Query{+ask, git} <> t:
      do IO<IO(List<&2, Up.Reply>)>:
        a : IO(Up.Answer) <- answer.up(lib, line, git)
        rest : IO(List<&2, Up.Reply>) <- query.each(lib, line, t)
        return up.then(ask, a, rest)

# every query, answered
def answer.queries(+lib: String, +line: Net.Line, qs: List<&2, Plan.Query>) -> IO(List<&2, Up.Reply>):
  do IO<List<&2, Up.Reply>>:
    go : IO(List<&2, Up.Reply>) <- query.each(lib, line, qs)
    go

# each question asked as it is recorded
def queries.same(asks: List<&2, Up.Ask>) -> List<&2, Plan.Query>:
  match asks:
    case []:
      []
    case +h <> t:
      Plan.Query{h, h} <> queries.same(t)

# every one of the upgrade's questions, answered
def answer.ups(+lib: String, +line: Net.Line, asks: List<&2, Up.Ask>) -> IO(List<&2, Up.Reply>):
  answer.queries(lib, line, queries.same(asks))

# ---------------------------------------------------------------------------
# executing a plan

# a write that did not happen stops the command
def wrote(ok: Bool, +at: String) -> IO(Unit):  # noqa: L001 IO: runs the plan (trusted in src/ez/app.bend)
  match ok:
    case True{}:
      IO.pure(Unit, Unit{})
    case False{}:
      IO.die(Unit, 1, "ez: " ++ at ++ " could not be written")

# a file that could not be written, tried once more with the directory it
# goes in made
def write.again(ok: Bool, +at: String, text: String) -> IO(Unit):
  match ok:
    case True{}:
      IO.pure(Unit, Unit{})
    case False{}:
      do IO<Unit>:
        _mk : String <- R.exec(["mkdir", "-p", P.dir(at)])
        done : Bool <- F.write(at, text)
        wrote(done, at)

# one file written, and the directory it goes in made when it is missing. A
# package's files mostly share a directory, and making one starts a process,
# so it is not asked for before every file.
def write(+at: String, +text: String) -> IO(Unit):  # noqa: L001 IO: runs the plan (trusted in src/ez/app.bend)
  do IO<Unit>:
    ok : Bool <- F.write(at, text)
    write.again(ok, at, text)

# every file of a tree, in order
def lay.all(+dir: String, fs: List<&2, W.Source>) -> IO(Unit):
  match fs:
    case []:
      IO.pure(Unit, Unit{})
    case W.Source{at, text} <> t:
      do IO<Unit>:
        write(dir ++ "/" ++ at, text)
        lay.all(dir, t)

# one effect
def exec(+lib: String, effect: Plan.Effect) -> IO(Unit):  # noqa: L001 IO: runs the plan (trusted in src/ez/app.bend)
  match effect:
    case Plan.Write{at, text}:
      write(at, text)
    case Plan.Lay{pl, hash, fs}:
      +dir = Plan.place.dir(lib, pl) ++ "/" ++ hash
      do IO<Unit>:
        _rm : String <- R.exec(["rm", "-rf", dir])
        lay.all(dir, fs)
    case Plan.Drop{hash}:
      do IO<Unit>:
        _rm : String <- R.exec(["rm", "-rf", ".ez/lib/" ++ hash])
        return Unit{}
    case Plan.Say{text}:
      IO.print(text)
    case Plan.Name{nv, hash}:
      write(lib ++ "/names/" ++ nv, L.name.text(hash))

# every effect, in order
def exec.all(+lib: String, es: List<&2, Plan.Effect>) -> IO(Unit):
  match es:
    case []:
      IO.pure(Unit, Unit{})
    case h <> t:
      do IO<Unit>:
        exec(lib, h)
        exec.all(lib, t)

# whether a path is a ledger's
def ledger.at(+at: String) -> Bool:
  Bool.or(String.eq(at, "ez.toml"), String.ends_with(at, "/ez.toml"))

# what is said of a ledger that could not keep its layout
def anew.text(at: String) -> String:
  "ez: " ++ at ++ " was written anew, since its layout could not be kept: any comments in it, and keys ez does not write, are lost"

# the line, when it was written anew
def anew.say(anew: Bool, at: String) -> IO(Unit):
  match anew:
    case True{}:
      IO.print(anew.text(at))
    case False{}:
      IO.pure(Unit, Unit{})

# the file a ledger's write goes over, nothing for any other file
def ledger.read(ledger: Bool, at: String) -> IO(Maybe<&2, String>):
  match ledger:
    case True{}:
      F.read(at)
    case False{}:
      IO.pure(Maybe<&2, String>, None{})

# a ledger that is there, written keeping what it has no reason to change
def ledger.kept(kept: Keep.Kept, +at: String) -> IO(Unit):
  Keep.Kept{text, anew} = kept
  do IO<Unit>:
    write(at, text)
    anew.say(anew, at)

# a ledger written, over the one there when there is one
def ledger.write(old: Maybe<&2, String>, +at: String, text: String) -> IO(Unit):
  match old:
    case None{}:
      write(at, text)
    case Some{was}:
      ledger.kept(Keep.keep(was, text), at)

# one effect of a command's plan, a ledger's write kept
def exec.kept(+lib: String, effect: Plan.Effect) -> IO(Unit):
  match effect:
    case Plan.Write{+at, text}:
      do IO<Unit>:
        old : Maybe<&2, String> <- ledger.read(ledger.at(at), at)
        ledger.write(old, at, text)
    case Plan.Lay{pl, hash, fs}:
      exec(lib, Plan.Lay{pl, hash, fs})
    case Plan.Drop{hash}:
      exec(lib, Plan.Drop{hash})
    case Plan.Say{text}:
      exec(lib, Plan.Say{text})
    case Plan.Name{nv, hash}:
      exec(lib, Plan.Name{nv, hash})

# every effect of a command's plan, in order
def exec.every(+lib: String, es: List<&2, Plan.Effect>) -> IO(Unit):
  match es:
    case []:
      IO.pure(Unit, Unit{})
    case h <> t:
      do IO<Unit>:
        exec.kept(lib, h)
        exec.every(lib, t)

# a status that is 0 ends nothing, so the program runs out and exits 0; any
# other exits with that status and the reason
def end.at(zero: Bool, +code: U32, +why: String) -> IO(Unit):
  match zero:
    case True{}:
      IO.pure(Unit, Unit{})
    case False{}:
      IO.die(Unit, code, why)

# how the command ends: with the status the planner gave its outcome
# (`Plan.status`, laws/ExitStatusSaysFailure.bend), and the reason when it
# refused
def end(+outcome: Plan.Outcome) -> IO(Unit):  # noqa: L001 IO: runs the plan (trusted in src/ez/app.bend)
  +code = Plan.status(outcome)
  end.at(U32.is_eq(code, 0), code, Plan.why(outcome))

# a plan, executed
def exec.plan(+lib: String, pl: Plan.Plan) -> IO(Unit):
  Plan.Plan{es, outcome} = pl
  do IO<Unit>:
    exec.every(lib, es)
    end(outcome)

# ---------------------------------------------------------------------------
# the loop

# the checkouts a lock that would end looks in for the packages it lacks, read
def along.step(
  nx: Al.Next,
  +lib: String,
  +line: Net.Line,
  +world: W.World,
  +known: Al.Known
) -> IO(Al.Moved):
  match nx:
    case Al.Ends{}:
      IO.pure(Al.Moved, Al.Stays{})
    case Al.Onward{now}:
      IO.pure(Al.Moved, Al.Moves{now, known})
    case Al.Search{+srcs}:
      do IO<Al.Moved>:
        us : List<&2, Up.Reply> <- answer.queries(lib, line, Plan.queries(W.args.here(world), Al.asks(srcs)))
        +now : Al.Known <- IO.pure(Al.Known, Al.more(known, srcs, us))
        return Al.moved(Al.next(world, now), now)

# where a lock that ends on this plan goes: it ends, or it goes on with the
# packages of its git dependencies' checkouts that it lacks
# (lock/along.bend)
def along(  # noqa: L001 IO: answers the planner's questions (trusted in src/ez/app.bend)
  +lib: String,
  +line: Net.Line,
  +pl: Plan.Plan,
  +world: W.World,
  +known: Al.Known
) -> IO(Al.Moved):
  along.step(Al.after(Relock.refuses(pl), world, known), lib, line, world, known)

# the same for a command that makes a lock after its own work, whose lock
# goes round on this World, none when it makes none
def along.read(
  got: Maybe<&2, W.World>,
  +lib: String,
  +line: Net.Line,
  +pl: Plan.Plan,
  +known: Al.Known
) -> IO(Al.Moved):
  match got:
    case None{}:
      IO.pure(Al.Moved, Al.Stays{})
    case Some{+world}:
      along(lib, line, pl, world, known)

# where the loop stands: the World it goes round on, what is known of the
# packages that may come along, and what the lock is of
type At is Data:  # noqa: L001 carried between the IO driver's steps
  At{back: WsUp.Back, kp: WsUp.Kept, hw: H.World, known: Al.Known, from: Al.From}

# the lock's end: its plan, or the loop gone on with another World
def loop.end(
  mv: Al.Moved,
  +held: Maybe<&2, H.Held>,
  +at: At,
  pl: Plan.Plan,
  go: At -> IO(Plan.Plan)
) -> IO(Plan.Plan):
  match mv:
    case Al.Stays{}:
      At{back, kp, hw, _known, from} = at
      IO.pure(Plan.Plan, Said.ended.kept(kp, from, held, back, H.world(hw), pl))
    case Al.Moves{world, now}:
      At{back, _kp, +hw, _known, from} = at
      +was = H.world(hw)
      go(At{WsUp.Alone{}, WsUp.Unkept{}, H.start(world), now, Al.from(W.args.upgrade(was), from, back, was)})

# what is kept, made again after a round that asked the upgrade something
def loop.kept(ups: List<&2, Plan.Query>, kp: WsUp.Kept, back: WsUp.Back, hw: H.World) -> WsUp.Kept:
  match ups:
    case []:
      kp
    case _h <> _t:
      WsUp.renewed(kp, back, H.world(hw))

# the planner's step: its questions answered and the loop gone round again,
# or its plan, which is the caller's to run
def loop.step(
  st: Plan.Step,
  +lib: String,
  +line: Net.Line,
  +held: Maybe<&2, H.Held>,
  at: At,
  go: At -> IO(Plan.Plan)
) -> IO(Plan.Plan):
  match st:
    case Plan.Asking{asks, +ups, names}:
      At{+back, kp, hw, known, from} = at
      do IO<Plan.Plan>:
        rs : List<&2, H.Heard> <- answer.round(lib, line, held, asks)
        us : List<&2, Up.Reply> <- answer.queries(lib, line, ups)
        ns : List<&2, H.Heard> <- answer.round(lib, line, held, names)
        +more : H.World <- IO.pure(H.World, H.more(hw, List.append(&2, H.Heard, rs, ns), us))
        go(At{back, loop.kept(ups, kp, back, more), more, known, from})
    case Plan.Run{+pl}:
      At{+back, +kp, +hw, +known, +from} = at
      do IO<Plan.Plan>:
        mv : Al.Moved <- along(lib, line, pl, WsUp.plans.kept(kp, back, H.world(hw)), known)
        loop.end(mv, held, At{back, kp, hw, known, from}, pl, go)

# the rounds the loop may take. Each round's questions come from the last
# round's answers (a package's imports are known once git has answered for
# it), so how many there will be is not known up front. This is a guard
# against a planner that keeps asking, not a limit on a lock: running out of
# it dies loudly. The walk inside each round takes its fuel from its inputs
# (`Plan.walk.fuel`).
def rounds() -> Nat:  # noqa: L001 the IO loop's fuel
  100000n

# the loop's step where it stands
def at.step(at: At) -> Plan.Step:
  At{back, kp, hw, _known, _from} = at
  WsUp.step.kept(kp, back, hw)

# the loop, under fuel. Every round adds at least one answer, since the
# planner never asks what the World answers already.
def loop(  # noqa: L001 IO driver: the interpreter's loop
  fuel: Nat,
  +lib: String,
  +line: Net.Line,
  +held: Maybe<&2, H.Held>,
  +at: At
) -> IO(Plan.Plan):
  match fuel:
    case 0n:
      IO.die(Plan.Plan, 1, "ez: the lock kept asking questions")
    case 1n+f:
      loop.step(at.step(at), lib, line, held, at, now => loop(f, lib, line, held, now))

# a member's package as the lock reads it: from BEND_LIB when a tree is laid
# there under its hash, as a git package's is (`git.seen`), and fresh from
# the committed tree, as the joint ledger walked it, otherwise
def settle.seen(got: Maybe<&2, String>, ask: W.Ask, answer: W.Answer, +lib: String, +hash: String) -> IO(W.Reply):
  match got:
    case None{}:
      IO.pure(W.Reply, W.Reply{ask, answer})
    case Some{text}:
      do IO<W.Reply>:
        a : W.Answer <- answer.lib(lib ++ "/" ++ hash, text)
        return W.Reply{ask, a}

# one member's package, so
def settle.one(rp: W.Reply, +lib: String) -> IO(W.Reply):
  W.Reply{+ask, answer} = rp
  +hash = W.ask.hash(ask)
  do IO<W.Reply>:
    got : Maybe<&2, String> <- manifest.at(lib, hash)
    settle.seen(got, ask, answer, lib, hash)

# every member's package, so
def settle(  # noqa: L001 IO: answers the planner's questions (trusted in src/ez/app.bend)
  rs: List<&2, W.Reply>,
  +lib: String
) -> IO(List<&2, W.Reply>):
  match rs:
    case []:
      IO.pure(List<&2, W.Reply>, [])
    case hd <> tl:
      do IO<List<&2, W.Reply>>:
        rp : W.Reply <- settle.one(hd, lib)
        rest : List<&2, W.Reply> <- settle(tl, lib)
        return rp <> rest

# the loop, from where the planner says its rounds begin
def loop.from(bg: WsUp.Begin, +lib: String, +line: Net.Line) -> IO(Plan.Plan):
  WsUp.Begin{+back, +world} = bg
  do IO<Plan.Plan>:
    +held : H.Held <- held.read()
    +known : Al.Known <- IO.pure(Al.Known, Al.known(H.held.deps(held)))
    loop(rounds(), lib, line, Some{held},
      At{back, WsUp.renewed(WsUp.kept.begin(back, world), back, world),
        H.start(Al.begin(world, Al.known.pool(known))), known, Al.Plain{}})

# the loop, on the ledger the lock is planned from, with the workspace's
# members already answered
def run.planned(pd: WsRun.Planned, +lib: String, up: Bool, only: String, here: String, +ls: W.Listing) -> IO(Unit):
  WsRun.Planned{led, +back, seeds} = pd
  do IO<Unit>:
    rs : List<&2, W.Reply> <- settle(seeds, lib)
    line : Net.Line <- Net.fetch.line()
    pl : Plan.Plan <- loop.from(WsUp.begin(back, W.World{W.Args{up, only, here}, led, ls, rs, []}), lib, line)
    exec.plan(lib, Unserved.hinted(back, ls, pl))

# `ez lock` and `ez lock --upgrade [--package only]`: the directory it runs
# in, the ledger and the listing read, every question answered, and the plan
# run
def run(+up: Bool, +only: String) -> IO(Unit):  # noqa: L001 IO entry of the command
  do IO<Unit>:
    IO.print_err(Say.resolving())
    lib : String <- bend.lib()
    +pwd : String <- R.exec(["pwd"])
    +own : Maybe<&2, Book.Book> <- WsRun.book.here()
    +ls : W.Listing <- read.sources(Front.enough(up, own))
    pd : WsRun.Planned <- WsRun.ledger(own, J.files(ls))
    run.planned(pd, lib, up, only, String.trim(R.text(pwd)), ls)
