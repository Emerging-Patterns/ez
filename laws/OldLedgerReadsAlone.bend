# An ez.toml whose sections each hold their own pin, as every one ez wrote
# before the lock held them does, reads as its text alone says, whatever the
# lock beside it holds. A dependency holds its pin when it has a `hash`, or
# is a workspace member's, which has none; a tool, when its git section has a
# `rev` and a `narHash`. So a project keeps working through the change, and a
# pin written in ez.toml is never overruled by a lock.
import Base
import ../src/ledger/manifest.bend as M
import ../src/lock/lock.bend as L
import ../src/lock/book.bend as Book

# whether every dependency holds its own pin
def deps.whole(ds: List<&2, M.Dep>) -> Bool:
  match ds:
    case []:
      True{}
    case hd <> tl:
      rest = deps.whole(tl)
      Bool.and(Book.dep.whole(hd), rest)

# whether every tool does
def tools.whole(ts: List<&2, M.Cli>) -> Bool:
  match ts:
    case []:
      True{}
    case hd <> tl:
      rest = tools.whole(tl)
      Bool.and(Book.source.whole(M.tool.source(hd)), rest)

# LAW: such a ledger reads as its text alone, whatever the lock holds
law whole_reads_alone:
  for +dir: String
  for +text: String
  for +pn: L.Pins
  for +name: String
  for +entry: String
  for +bin: String
  for +hub: String
  for +pubas: String
  for +pubver: String
  for +ds: List<&2, M.Dep>
  for +ts: List<&2, M.Cli>
  for good: {M.parse(text) == M.Good{M.Manifest{name, entry, bin, hub, pubas, pubver, ds, ts}} : M.Read}
  for +wd: {deps.whole(ds) == True{} : Bool}
  for +wt: {tools.whole(ts) == True{} : Bool}
  {Book.read(Book.Book{text, dir, pn}) == M.Good{M.Manifest{name, entry, bin, hub, pubas, pubver, ds, ts}} : M.Read}

# LAW: and beside asks that need the lock, a dependency that holds its own
# pin reads as it is
law whole_dep_alone:
  for +dir: String
  for +asked: M.Dep
  for +rec: M.Dep
  for own: {Book.dep.whole(asked) == True{} : Bool}
  {Book.dep.fill(dir, asked, rec) == asked : M.Dep}

# LAW: and so does a tool
law whole_tool_alone:
  for +dir: String
  for +asked: M.Cli
  for +rec: M.Cli
  for own: {Book.source.whole(M.tool.source(asked)) == True{} : Bool}
  {Book.tool.fill(dir, asked, rec) == asked : M.Cli}
