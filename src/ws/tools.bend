# ws/tools: the ledger and lock a tool command reads, `ez tool run`,
# `install`, `upgrade` and `sync` (laws/WorkspaceToolPins.bend). A project of
# its own reads its own two files. A workspace has one lock, at its root, and
# its pins are in the root's ledger and every member's, so a command run
# anywhere in one reads them all, joined as `ez lock` joins them
# (ws/joint.bend), and the root's lock. The command is not run again at the
# root: a relative path target, and the program started, stay where the
# command was given. Which files are read and what they make is decided here;
# ws/run.bend only reads them.
import Base
import ../pkg/path.bend as P
import ../ledger/manifest.bend as M
import ../ledger/render.bend as Rend
import ../lock/book.bend as Book
import ../lock/lock.bend as L
import ../toml/toml.bend as T
import ./workspace.bend as W
import ./root.bend as R
import ./joint.bend as J

# where the files are: beside the command, under a workspace's root, or
# nowhere, because the search for the root was refused
type At is Data:
  Mine{}
  Under{dir: String}
  Nowhere{why: String}

# where they are, from what the search found. `top` is the top of the
# checkout, as git printed it.
def at(+top: String, found: R.Found) -> At:
  match found:
    case R.Alone{}:
      Mine{}
    case R.Within{root, _rel}:
      Under{P.join(top, W.segs.text(root))}
    case R.Broken{why}:
      Nowhere{why}

# what was read: a project's own ez.toml and lock; a workspace root's, with
# every other ez.toml git lists under it; or why nothing was
type Files is Data:
  Own{toml: Maybe<&2, String>, lock: Maybe<&2, String>}
  Rooted{toml: String, lock: Maybe<&2, String>, found: List<&2, J.Found>}
  Unreadable{why: String}

# what a tool command goes on with: the ledger and lock texts, or why it
# cannot
type Read is Data:
  Read{ledger: Maybe<&2, String>, lock: Maybe<&2, String>}
  Stop{why: String}

# the pins of a lock that may not be there
def pins(lock: Maybe<&2, String>) -> L.Pins:
  match lock:
    case None{}:
      Book.none()
    case Some{text}:
      Book.pins.read(text)

# the tools a lock records, none for no lock
def recorded(lock: Maybe<&2, String>) -> List<&2, M.Cli>:
  match lock:
    case None{}:
      []
    case Some{text}:
      M.tools(T.sects(T.parse(text)))

# a declaration kept, when it is one the command asks about
def asked.put(hit: Bool, pin: M.Cli, rest: List<&2, M.Cli>) -> List<&2, M.Cli>:
  match hit:
    case True{}:
      pin <> rest
    case False{}:
      rest

# the declarations of one name
def asked.named(ts: List<&2, M.Cli>, +name: String) -> List<&2, M.Cli>:
  match ts:
    case []:
      []
    case +hd <> tl:
      asked.put(String.eq(M.tool.name(hd), name), hd, asked.named(tl, name))

# the declarations a command asks about: a target's, or, for a sync, which
# has no target, every one. A target no ledger pins asks about none.
def asked(want: Maybe<&2, String>, ts: List<&2, M.Cli>) -> List<&2, M.Cli>:
  match want:
    case None{}:
      ts
    case Some{name}:
      asked.named(ts, name)

# the ledger in a directory, as a path from the root
def ledger.at(+dir: List<&2, String>) -> String:
  P.join(W.segs.text(dir), "ez.toml")

# the path of a ledger when it declares the tool, else what the rest hold
def holder.put(hit: Bool, +dir: List<&2, String>, rest: List<&2, String>) -> List<&2, String>:
  match hit:
    case True{}:
      ledger.at(dir) <> rest
    case False{}:
      rest

# whether these tools, one ledger's, declare this tool exactly as given
def declares(ts: List<&2, M.Cli>, +pin: M.Cli) -> Bool:
  J.tool.eq(M.tool.find(ts, M.tool.name(pin)), pin)

# the members' ledgers that hold this declaration, in the order they are read
def holders(ms: List<&2, J.Member>, +pin: M.Cli) -> List<&2, String>:
  match ms:
    case []:
      []
    case J.Member{+dir, mm} <> tl:
      holder.put(declares(J.members.tools([J.Member{dir, mm}]), pin), dir, holders(tl, pin))

# the first path of a list, "ez.toml" for none
def first(ps: List<&2, String>) -> String:
  match ps:
    case []:
      "ez.toml"
    case h <> _t:
      h

# the root's tools
def root.tools(root: M.Manifest) -> List<&2, M.Cli>:
  M.Manifest{_n, _e, _b, _h, _pa, _pv, _ds, ts} = root
  ts

# the root's ledger when it declares it, else the first member's that does
def holder.at(rooted: Bool, ms: List<&2, J.Member>, pin: M.Cli) -> String:
  match rooted:
    case True{}:
      "ez.toml"
    case False{}:
      first(holders(ms, pin))

# the ledger that holds a declaration
def holder(root: M.Manifest, ms: List<&2, J.Member>, +pin: M.Cli) -> String:
  holder.at(declares(root.tools(root), pin), ms, pin)

# ---------------------------------------------------------------------------
# the pins of a workspace

# a declaration that is not the first given, or the rest's
def other.put(same: Bool, pin: M.Cli, rest: M.Cli) -> M.Cli:
  match same:
    case True{}:
      rest
    case False{}:
      pin

# the first of these declarations that is not this one
def other(ts: List<&2, M.Cli>, +pin: M.Cli) -> M.Cli:
  match ts:
    case []:
      pin
    case +hd <> tl:
      other.put(J.tool.eq(hd, pin), hd, other(tl, pin))

# why two declarations of one tool that differ are refused, naming the
# ledger that holds each
def differs(+root: M.Manifest, +ms: List<&2, J.Member>, +ts: List<&2, M.Cli>) -> String:
  +name = J.tools.clash.go(ts, ts)
  +named = asked.named(ts, name)
  +one = M.tool.find(named, name)
  "ez: " ++ holder(root, ms, one) ++ " and " ++ holder(root, ms, other(named, one)) ++
    " pin the tool " ++ name ++ " differently"

# whether a declaration is one the lock pins otherwise: it has a record of
# the name, made from another ask
def stale(+pin: M.Cli, recs: List<&2, M.Cli>) -> Bool:
  +rec = M.tool.find(recs, M.tool.name(pin))
  Bool.and(Bool.not(String.is_empty(M.tool.name(rec))), Bool.not(Book.tool.held("", pin, rec)))

# a declaration when the lock pins it otherwise, or the rest's
def edited.put(hit: Bool, pin: M.Cli, rest: Maybe<&2, M.Cli>) -> Maybe<&2, M.Cli>:
  match hit:
    case True{}:
      Some{pin}
    case False{}:
      rest

# the first declaration edited since the lock was made
def edited(ts: List<&2, M.Cli>, +recs: List<&2, M.Cli>) -> Maybe<&2, M.Cli>:
  match ts:
    case []:
      None{}
    case +hd <> tl:
      edited.put(stale(hd, recs), hd, edited(tl, recs))

# the ledger the planner reads in a workspace: the root's `[package]` table
# with every pinned tool, each name once, and no dependency, which no tool
# command reads
def model(root: M.Manifest, ms: List<&2, J.Member>) -> M.Manifest:
  M.Manifest{nn, ee, bb, hh, pa, pv, _ds, ts} = root
  M.Manifest{nn, ee, bb, hh, pa, pv, [],
    J.tools.firsts(List.append(&2, M.Cli, ts, J.members.tools(ms)))}

# the workspace's ledger, unless a pin asked about was edited, naming the
# ledger that holds it
def locked(
  got: Maybe<&2, M.Cli>,
  +root: M.Manifest,
  +ms: List<&2, J.Member>,
  lock: Maybe<&2, String>
) -> Read:
  match got:
    case None{}:
      Read{Some{Rend.show(model(root, ms))}, lock}
    case Some{+pin}:
      Stop{"ez: tools." ++ M.tool.name(pin) ++ " in " ++ holder(root, ms, pin) ++
        " is not what ez.lock.toml pins; run ez lock"}

# the pins joined, once it is known whether those asked about agree
def joined(
  agree: Bool,
  +mine: List<&2, M.Cli>,
  +root: M.Manifest,
  +ms: List<&2, J.Member>,
  +lock: Maybe<&2, String>
) -> Read:
  match agree:
    case True{}:
      locked(edited(mine, recorded(lock)), root, ms, lock)
    case False{}:
      Stop{differs(root, ms, mine)}

# the pins of the root and every member, for a command that asks about `want`
def join(want: Maybe<&2, String>, +root: M.Manifest, +ms: List<&2, J.Member>, lock: Maybe<&2, String>) -> Read:
  +mine = asked(want, J.all.tools(root, ms))
  joined(J.tools.agree(mine), mine, root, ms, lock)

# the members' ledgers joined, once each was read
def read.members(rd: J.Read, want: Maybe<&2, String>, +root: M.Manifest, lock: Maybe<&2, String>) -> Read:
  match rd:
    case J.Unread{why}:
      Stop{why}
    case J.Read{ms}:
      join(want, root, ms, lock)

# the members read, once the root's ledger was
def read.root(
  rd: M.Read,
  want: Maybe<&2, String>,
  fs: List<&2, J.Found>,
  dirs: List<&2, List<&2, String>>,
  lock: Maybe<&2, String>
) -> Read:
  match rd:
    case M.Bad{why}:
      Stop{"ez: error: " ++ why}
    case M.Good{root}:
      read.members(J.read.all(fs, dirs), want, root, lock)

# the root's ledger read, once the member set is known
def read.set(
  ms: W.Members,
  want: Maybe<&2, String>,
  book: Book.Book,
  fs: List<&2, J.Found>,
  lock: Maybe<&2, String>
) -> Read:
  match ms:
    case W.Refused{why}:
      Stop{why}
    case W.Members{_root, dirs}:
      read.root(Book.asked(book), want, fs, dirs, lock)

# what the root's `[workspace]` table says
def read.spec(
  rd: W.Read,
  want: Maybe<&2, String>,
  +toml: String,
  +fs: List<&2, J.Found>,
  +lock: Maybe<&2, String>
) -> Read:
  match rd:
    case W.Lone{}:
      Read{Some{toml}, lock}
    case W.Bad{why}:
      Stop{why}
    case W.Root{spec}:
      read.set(W.members(spec, W.root.of(toml), J.ledgers(fs)), want, Book.Book{toml, "", pins(lock)}, fs, lock)

# what a tool command goes on with. `want` is the target of `ez tool run`,
# `install` or `upgrade`, and None for `sync`.
def read(want: Maybe<&2, String>, files: Files) -> Read:
  match files:
    case Own{toml, lock}:
      Read{toml, lock}
    case Rooted{+toml, lock, found}:
      read.spec(W.spec.of(toml), want, toml, found, lock)
    case Unreadable{why}:
      Stop{why}
