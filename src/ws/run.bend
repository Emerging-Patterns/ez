# ws/run: the interpreter's half of workspaces. It reads what the root search
# asks for (ws/root.bend) and runs the hop ws/hop.bend decides, and for `ez
# lock` it reads every ez.toml git lists under a workspace root so that
# ws/joint.bend can join them. It decides nothing: where the root is, whether
# to run again there, which ledgers are members and what the lock is planned
# from are the pure modules'. That it reads and runs faithfully is
# trusted in ez/app.bend. It runs programs, so no law imports it.
import Base
import snap@1.7.0.0/main.bend as Sn
import ../io/file.bend as F
import ../share/args.bend as Args
import ../share/pass.bend as Pass
import ../ledger/render.bend as Rend
import ./workspace.bend as W
import ./root.bend as R
import ./hop.bend as H
import ./joint.bend as J
import ./up.bend as U
import ../pkg/path.bend as P
import ../pkg/pkg.bend as K
import ../lock/world.bend as LW
import ../lock/lock.bend as L
import ../lock/book.bend as Book
import ./doctor.bend as Doc
import ./relock.bend as Rel
import ./tools.bend as Tools

# what the search found, and the top of the checkout it searched from
type Searched is Data:  # noqa: L001 carried between the IO driver's steps
  Searched{top: String, found: R.Found}

# a directory's ez.toml, from the top of the checkout
def ledger.path(+top: String, ds: List<&2, String>) -> String:
  top ++ "/" ++ W.segs.text(List.append(&2, String, ds, ["ez.toml"]))

# the ez.toml of every directory the search asks about, nearest first
def read.ups(+top: String, asks: List<&2, R.Ask>) -> IO(List<&2, R.Up>):
  match asks:
    case []:
      IO.pure(List<&2, R.Up>, [])
    case R.Ask{+ds, rs} <> tl:
      do IO<List<&2, R.Up>>:
        tx : Maybe<&2, String> <- F.read(ledger.path(top, ds))
        rest : List<&2, R.Up> <- read.ups(top, tl)
        return R.Up{ds, rs, tx} <> rest

# the search, once git said where ez runs. Outside a checkout there is no
# committed ledger above, so no workspace: the directory is its own project.
def search.at(here: Maybe<&2, List<&2, String>>, +top: String) -> IO(Searched):
  match here:
    case None{}:
      IO.pure(Searched, Searched{"", R.Alone{}})
    case Some{hs}:
      do IO<Searched>:
        ups : List<&2, R.Up> <- read.ups(top, R.asks(hs))
        return Searched{top, R.root.go(ups)}

# where ez runs, from what git printed, or nothing when git could not say
def here.git(ok: Bool, +text: String) -> Maybe<&2, List<&2, String>>:
  match ok:
    case True{}:
      R.here.of(String.trim(text))
    case False{}:
      None{}

# the search for the root, from where ez runs up to the top of its checkout
def search() -> IO(Searched):  # noqa: L001 IO: searches up for the workspace root
  do IO<Searched>:
    +pre : String <- Sn.exec(["git", "rev-parse", "--show-prefix"])
    +top : String <- Sn.exec(["git", "rev-parse", "--show-toplevel"])
    search.at(here.git(Bool.and(Sn.ok(pre), Sn.ok(top)), Sn.text(pre)), String.trim(Sn.text(top)))

# the program's own name, and every word after it
def argv() -> IO(List<&2, String>):  # noqa: L001 IO: reads argv
  do IO<List<&2, String>>:
    xs : List<&1, String> <- IO.args()
    return Args.copy(xs)

# the same words run again at the root
def hop.go(+dir: String, +pwd: String, xs: List<&2, String>) -> IO(U32):
  match xs:
    case []:
      IO.pure(U32, 1)
    case +prog <> rest:
      Pass.run(H.line(dir, pwd, prog, rest))

# the hop's status, as this command's
def hop.end(zero: Bool, +code: U32) -> IO(Unit):
  match zero:
    case True{}:
      IO.pure(Unit, Unit{})
    case False{}:
      IO.exit(code)

# a run at the root, which ends as that run ended
def hop.run(+dir: String) -> IO(Unit):
  do IO<Unit>:
    +pwd : String <- Sn.exec(["pwd"])
    xs : List<&2, String> <- argv()
    +code : U32 <- hop.go(dir, String.trim(Sn.text(pwd)), xs)
    hop.end(U32.is_eq(code, 0), code)

# a command acted on as its hop says
def hop.at(hop: H.Hop, go: Unit -> IO(Unit)) -> IO(Unit):
  match hop:
    case H.Here{}:
      go(Unit{})
    case H.Stop{why}:
      IO.die(Unit, 1, why)
    case H.Hop{dir}:
      hop.run(dir)

# what the search found, acted on
def at.searched(st: Searched, go: Unit -> IO(Unit)) -> IO(Unit):
  Searched{+top, found} = st
  hop.at(H.hop(top, found), go)

# a whole-workspace command, `ez lock`, `ez fetch`, `ez tree` or `ez doctor`:
# run where it is when that is its project's root, and again at the root when
# it is run in a member
def at.root(go: Unit -> IO(Unit)) -> IO(Unit):
  do IO<Unit>:
    st : Searched <- search()
    at.searched(st, go)

# ---------------------------------------------------------------------------
# the ledger `ez lock` is planned from

# the command that lists every ez.toml git tracks, and every file besides the
# `.bend` ones that a member's walk may take along
def ledgers.args(git: List<&2, String>) -> List<&2, String>:
  List.append(&2, String, git, List.append(&2, String,
    ["-c", "core.quotepath=off", "ls-files", "--", ":(glob)**/ez.toml"], K.along.paths()))

# every file so listed, read
def read.found(ps: List<&2, String>, +pn: L.Pins) -> IO(List<&2, J.Found>):
  match ps:
    case []:
      IO.pure(List<&2, J.Found>, [])
    case +hd <> tl:
      do IO<List<&2, J.Found>>:
        mm : Maybe<&2, String> <- F.read(hd)
        rest : List<&2, J.Found> <- read.found(tl, pn)
        return J.found(hd, F.text_of(mm), pn) <> rest

# the ledger `ez lock` is planned from, what an upgrade needs to write its
# pins back, and the answers the lock reads the workspace's members from
type Planned is Data:  # noqa: L001 carried between the IO driver's steps
  Planned{ledger: Maybe<&2, Book.Book>, back: U.Back, seeds: List<&2, LW.Reply>}

# the joint ledger, as the lock reads it, or the refusal that leaves none
def joint.at(
  jj: J.Joint,
  +book: Book.Book,
  +spec: W.Spec,
  +fs: List<&2, J.Found>,
  +files: List<&2, K.Source>,
  +lock: String
) -> IO(Planned):
  match jj:
    case J.Lone{}:
      IO.pure(Planned, Planned{Some{book}, U.Alone{}, []})
    case J.Clash{why}:
      IO.die(Planned, 1, why)
    case J.Joint{+mm}:
      IO.pure(Planned, Planned{Some{Book.alone(Rend.show(mm))}, U.Back{book, spec, fs, lock},
        J.seeds(J.Joint{mm}, J.tree(fs, files))})

# a workspace root's ledger joined with every member's, once git listed them
def joint.listed(
  ok: Bool,
  +book: Book.Book,
  +spec: W.Spec,
  +out: String,
  +files: List<&2, K.Source>
) -> IO(Planned):
  match ok:
    case True{}:
      do IO<Planned>:
        +fs : List<&2, J.Found> <- read.found(Args.nonempty(String.lines(out)), Book.held(book))
        lk : Maybe<&2, String> <- F.read("ez.lock.toml")
        joint.at(J.joint(book, fs, files), book, spec, fs, files, F.text_of(lk))
    case False{}:
      IO.die(Planned, 1,
        "ez: a workspace is locked from the ez.toml files git tracks, and git could not list them: " ++
          String.trim(out))

# a workspace root's ledger joined with every member's
def joint.go(+book: Book.Book, +spec: W.Spec, +files: List<&2, K.Source>) -> IO(Planned):
  do IO<Planned>:
    +out : String <- Sn.exec(ledgers.args(["git"]))
    joint.listed(Sn.ok(out), book, spec, Sn.text(out), files)

# what one ledger's text says: no workspace, read as it is; a workspace root,
# whose members are read and joined; or a table that cannot be read, which
# the joint ledger refuses
def joint.read(rd: W.Read, +book: Book.Book, +files: List<&2, K.Source>) -> IO(Planned):
  match rd:
    case W.Lone{}:
      IO.pure(Planned, Planned{Some{book}, U.Alone{}, []})
    case W.Bad{why}:
      IO.die(Planned, 1, why)
    case W.Root{+spec}:
      joint.go(book, spec, files)

# the ledger `ez lock` is planned from: ez.toml as it is, or, at a workspace
# root, the joint ledger of the root and every member. `files` are the
# committed `.bend` files, which a member's package is walked over.
def ledger(  # noqa: L001 IO: answers the planner's questions (trusted in src/ez/app.bend)
  led: Maybe<&2, Book.Book>,
  +files: List<&2, K.Source>
) -> IO(Planned):
  match led:
    case None{}:
      IO.pure(Planned, Planned{None{}, U.Alone{}, []})
    case Some{+book}:
      joint.read(W.spec.of(Book.text(book)), book, files)

# ---------------------------------------------------------------------------
# a member's own commands

# an environment variable's text; unset, ""
def env.text(rr: Result<&1, &1, U32 & String, String>) -> String:
  match rr:
    case Fail{_e}:
      ""
    case Done{ss}:
      String.trim(ss)

# BEND_LIB as the environment has it, "" for unset
def env.lib() -> IO(String):
  do IO<String>:
    rr : Result<&1, &1, U32 & String, String> <- IO.get_env("BEND_LIB")
    return env.text(rr)

# the same words run again where they are, with BEND_LIB set
def lib.go(+at: String, +pwd: String, xs: List<&2, String>) -> IO(U32):
  match xs:
    case []:
      IO.pure(U32, 1)
    case +prog <> rest:
      Pass.run(H.lib.line(at, pwd, prog, rest))

# a command acted on as the library decision says: where it is, again where it
# is with BEND_LIB set to the root's, or not at all
def lib.at(lib: H.Lib, go: Unit -> IO(Unit)) -> IO(Unit):
  match lib:
    case H.Keep{}:
      go(Unit{})
    case H.Set{+at}:
      do IO<Unit>:
        +pwd : String <- Sn.exec(["pwd"])
        xs : List<&2, String> <- argv()
        +code : U32 <- lib.go(at, String.trim(Sn.text(pwd)), xs)
        hop.end(U32.is_eq(code, 0), code)
    case H.Refuse{why}:
      IO.die(Unit, 1, why)

# what the search found, acted on for a member's own command
def in.searched(st: Searched, +env: String, go: Unit -> IO(Unit)) -> IO(Unit):
  Searched{+top, found} = st
  lib.at(H.lib(top, found, env), go)

# a command that acts on a member's own ledger and entry, `ez add`, `ez
# remove`, `ez check`, `ez build`, `ez run` and `ez publish`: run where it is,
# with the root's library when it is run in a member
def in.member(go: Unit -> IO(Unit)) -> IO(Unit):
  do IO<Unit>:
    st : Searched <- search()
    +env : String <- env.lib()
    in.searched(st, env, go)

# every file so listed under a directory, read
def read.under(+dir: String, ps: List<&2, String>, +pn: L.Pins) -> IO(List<&2, J.Found>):
  match ps:
    case []:
      IO.pure(List<&2, J.Found>, [])
    case +hd <> tl:
      do IO<List<&2, J.Found>>:
        mm : Maybe<&2, String> <- F.read(dir ++ "/" ++ hd)
        rest : List<&2, J.Found> <- read.under(dir, tl, pn)
        return J.found(hd, F.text_of(mm), pn) <> rest

# every listed file under a directory, read, as the walk takes it
def files.under(+dir: String, ps: List<&2, String>) -> IO(List<&2, K.Source>):
  match ps:
    case []:
      IO.pure(List<&2, K.Source>, [])
    case +hd <> tl:
      do IO<List<&2, K.Source>>:
        mm : Maybe<&2, String> <- F.read(dir ++ "/" ++ hd)
        rest : List<&2, K.Source> <- files.under(dir, tl)
        return K.Source{hd, F.text_of(mm)} <> rest

# ---------------------------------------------------------------------------
# what `ez add` and `ez remove` read of the root

# every listed file under a directory, read, as the lock takes it
def sources.under(+dir: String, ps: List<&2, String>) -> IO(List<&2, LW.Source>):
  match ps:
    case []:
      IO.pure(List<&2, LW.Source>, [])
    case +hd <> tl:
      do IO<List<&2, LW.Source>>:
        mm : Maybe<&2, String> <- F.read(dir ++ "/" ++ hd)
        rest : List<&2, LW.Source> <- sources.under(dir, tl)
        return LW.Source{hd, F.text_of(mm)} <> rest

# the `.bend` files git lists under a directory, once it listed them
def listing.listed(ok: Bool, +dir: String, +out: String) -> IO(LW.Listing):
  match ok:
    case True{}:
      do IO<LW.Listing>:
        fs : List<&2, LW.Source> <- sources.under(dir, Args.nonempty(String.lines(out)))
        return LW.Listed{fs}
    case False{}:
      IO.pure(LW.Listing, LW.Unlisted{
        "ez: ez lock reads the .bend files git tracks, and git could not list them: " ++ String.trim(out)})

# every `.bend` file git tracks under a directory, with its text, each path
# from it, as `ez lock` run there lists them
def listing.at(+dir: String) -> IO(LW.Listing):
  do IO<LW.Listing>:
    +out : String <- Sn.exec(["git", "-C", dir, "-c", "core.quotepath=off", "ls-files", "--", "*.bend"])
    listing.listed(Sn.ok(out), dir, Sn.text(out))

# what a command run at `rel` from the root at `at` reads of the root: its
# ledger, every ez.toml and `.bend` file git lists under it, and its lock
def rooted(+at: String, rel: List<&2, String>) -> IO(Rel.Rooted):  # noqa: L001 IO: reads the workspace
  do IO<Rel.Rooted>:
    mm : Maybe<&2, String> <- F.read(at ++ "/ez.toml")
    +lk : Maybe<&2, String> <- F.read(at ++ "/ez.lock.toml")
    +pn : L.Pins <- IO.pure(L.Pins, Book.pins.read(F.text_of(lk)))
    +out : String <- Sn.exec(ledgers.args(["git", "-C", at]))
    fs : List<&2, J.Found> <- read.under(at, Args.nonempty(String.lines(Sn.text(out))), pn)
    ls : LW.Listing <- listing.at(at)
    return Rel.Rooted{at, rel, Book.Book{F.text_of(mm), "", pn}, fs, ls, F.text_of(lk)}

# where `ez add` or `ez remove` runs, in what the search found
def ws.found(+top: String, found: R.Found) -> IO(Rel.Ws):
  match found:
    case R.Within{root, rel}:
      do IO<Rel.Ws>:
        rt : Rel.Rooted <- rooted(P.join(top, W.segs.text(root)), rel)
        return Rel.Inside{rt}
    case _:
      IO.pure(Rel.Ws, Rel.Own{})

# and once the search was made
def ws.searched(st: Searched) -> IO(Rel.Ws):
  Searched{+top, found} = st
  ws.found(top, found)

# where `ez add` or `ez remove` runs: in a project of its own, or in a
# workspace, with what it reads of the root
# (laws/WorkspaceAddRemoveRelock.bend)
def relock.ws() -> IO(Rel.Ws):
  do IO<Rel.Ws>:
    st : Searched <- search()
    ws.searched(st)

# the lock, once the search was made
def lock.searched(st: Searched) -> String:
  Searched{+top, found} = st
  H.lock(top, found)

# the lock a member's own command reads: the root's, in a workspace
def lock.path() -> IO(String):
  do IO<String>:
    st : Searched <- search()
    return lock.searched(st)

# an ez.toml where ez runs with the pins of its lock, once the search was made
def book.searched(st: Searched, toml: Maybe<&2, String>) -> IO(Maybe<&2, Book.Book>):
  Searched{+top, +found} = st
  do IO<Maybe<&2, Book.Book>>:
    lk : Maybe<&2, String> <- F.read(H.lock(top, found))
    return Book.of.files(toml, H.lock.under(found), lk)

# the ez.toml where ez runs, with the pins of its lock: the root's, in a
# workspace. None when there is no ez.toml.
def book.here() -> IO(Maybe<&2, Book.Book>):
  do IO<Maybe<&2, Book.Book>>:
    mm : Maybe<&2, String> <- F.read("ez.toml")
    st : Searched <- search()
    book.searched(st, mm)

# ---------------------------------------------------------------------------
# what `ez tool run`, `install`, `upgrade` and `sync` read
# (laws/WorkspaceToolPins.bend)

# a workspace root's ledger, its lock and every other ez.toml git lists under
# it, once git listed them
def tool.listed(ok: Bool, +at: String, +out: String) -> IO(Tools.Files):
  match ok:
    case True{}:
      do IO<Tools.Files>:
        mm : Maybe<&2, String> <- F.read(at ++ "/ez.toml")
        +lk : Maybe<&2, String> <- F.read(at ++ "/ez.lock.toml")
        fs : List<&2, J.Found> <- read.under(at, Args.nonempty(String.lines(out)), Tools.pins(lk))
        return Tools.Rooted{F.text_of(mm), lk, fs}
    case False{}:
      IO.pure(Tools.Files, Tools.Unreadable{
        "ez: a workspace's tools are read from the ez.toml files git tracks, and git could not list them: " ++
          String.trim(out)})

# the files where the search says they are
def tool.at(at: Tools.At) -> IO(Tools.Files):
  match at:
    case Tools.Mine{}:
      do IO<Tools.Files>:
        mm : Maybe<&2, String> <- F.read("ez.toml")
        lk : Maybe<&2, String> <- F.read("ez.lock.toml")
        return Tools.Own{mm, lk}
    case Tools.Under{+dir}:
      do IO<Tools.Files>:
        +out : String <- Sn.exec(["git", "-C", dir, "-c", "core.quotepath=off", "ls-files", "--",
          ":(glob)**/ez.toml"])
        tool.listed(Sn.ok(out), dir, Sn.text(out))
    case Tools.Nowhere{why}:
      IO.pure(Tools.Files, Tools.Unreadable{why})

# once the search was made
def tool.searched(st: Searched) -> IO(Tools.Files):
  Searched{+top, found} = st
  tool.at(Tools.at(top, found))

# what a tool command run here reads
def tool.files() -> IO(Tools.Files):
  do IO<Tools.Files>:
    st : Searched <- search()
    tool.searched(st)

# ---------------------------------------------------------------------------
# `ez doctor` at a workspace root

# a workspace root's ledger and every member's, read for the doctor
def doctor.root(+book: Book.Book) -> IO(Doc.Doctored):
  do IO<Doc.Doctored>:
    +out : String <- Sn.exec(ledgers.args(["git"]))
    +fs : List<&2, J.Found> <- read.found(Args.nonempty(String.lines(Sn.text(out))), Book.held(book))
    +bend : String <- Sn.exec(["git", "-c", "core.quotepath=off", "ls-files", "--", "*.bend"])
    files : List<&2, K.Source> <- files.under(".", Args.nonempty(String.lines(Sn.text(bend))))
    return Doc.joint(J.joint(book, fs, files), book, fs)

# what one ledger's text says, for the doctor
def doctor.read(rd: W.Read, +book: Book.Book) -> IO(Doc.Doctored):
  match rd:
    case W.Lone{}:
      IO.pure(Doc.Doctored, Doc.Doctored{Some{book}, Doc.Alone{}})
    case W.Bad{why}:
      IO.pure(Doc.Doctored, Doc.Doctored{Some{book}, Doc.Back{book, [], why}})
    case W.Root{_spec}:
      doctor.root(book)

# the ledger `ez doctor` judges: ez.toml as it is, or, at a workspace root,
# the joint ledger of the root and every member
def doctor.ledger(led: Maybe<&2, Book.Book>) -> IO(Doc.Doctored):
  match led:
    case None{}:
      IO.pure(Doc.Doctored, Doc.Doctored{None{}, Doc.Alone{}})
    case Some{+book}:
      doctor.read(W.spec.of(Book.text(book)), book)
