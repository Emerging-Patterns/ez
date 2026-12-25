# proofs of laws/OldLedgerReadsAlone.bend
import Base
import ../src/check/eq.bend as Eq
import ../src/ledger/manifest.bend as M
import ../src/lock/lock.bend as L
import ../src/lock/book.bend as Book
import ../laws/OldLedgerReadsAlone.bend as Laws

def Laws.whole_dep_alone(dir, asked, rec, own):
  %Equal.sym(Bool, Book.dep.whole(asked), True{}, own)
    : {Book.dep.pick(Bool.and(Bool.not(_), Book.dep.answers(dir, asked, rec)), asked, rec) == asked : M.Dep}
  {==}

def Laws.whole_tool_alone(dir, asked, rec, own):
  match asked:
    case M.Cli{+name, +entry, +bin, +src}:
      %Equal.sym(Bool, Book.source.whole(src), True{}, own)
        : {M.Cli{name, entry, bin, Book.tool.pick(Bool.and(Bool.not(_),
            Bool.and(Book.source.whole(M.tool.source(rec)), Book.source.answers(dir, src, M.tool.source(rec)))), src,
            M.tool.source(rec))} == M.Cli{name, entry, bin, src} : M.Cli}
      {==}

# LAW: dependencies that each hold their own pin are filled with nothing
law deps_fill_whole:
  for +dir: String
  for ds: List<&2, M.Dep>
  for +recs: List<&2, M.Dep>
  for +all: {Laws.deps.whole(ds) == True{} : Bool}
  {Book.deps.fill(dir, ds, recs) == ds : List<&2, M.Dep>}

def deps_fill_whole(dir, ds, recs, all):
  match ds:
    case []:
      {==}
    case +hd <> +tl:
      %Equal.sym(M.Dep, Book.dep.fill(dir, hd, M.find(recs, M.dep.name(hd))), hd,
        Laws.whole_dep_alone(dir, hd, M.find(recs, M.dep.name(hd)),
          Eq.and.left(Book.dep.whole(hd), Laws.deps.whole(tl), all)))
        : {_ <> Book.deps.fill(dir, tl, recs) == hd <> tl : List<&2, M.Dep>}
      Equal.cong(List<&2, M.Dep>, List<&2, M.Dep>, xs => hd <> xs, Book.deps.fill(dir, tl, recs), tl,
        deps_fill_whole(dir, tl, recs, Eq.and.right(Book.dep.whole(hd), Laws.deps.whole(tl), all)))

# LAW: and so are tools
law tools_fill_whole:
  for +dir: String
  for ts: List<&2, M.Cli>
  for +recs: List<&2, M.Cli>
  for +all: {Laws.tools.whole(ts) == True{} : Bool}
  {Book.tools.fill(dir, ts, recs) == ts : List<&2, M.Cli>}

def tools_fill_whole(dir, ts, recs, all):
  match ts:
    case []:
      {==}
    case +hd <> +tl:
      %Equal.sym(M.Cli, Book.tool.fill(dir, hd, M.tool.find(recs, M.tool.name(hd))), hd,
        Laws.whole_tool_alone(dir, hd, M.tool.find(recs, M.tool.name(hd)),
          Eq.and.left(Book.source.whole(M.tool.source(hd)), Laws.tools.whole(tl), all)))
        : {_ <> Book.tools.fill(dir, tl, recs) == hd <> tl : List<&2, M.Cli>}
      Equal.cong(List<&2, M.Cli>, List<&2, M.Cli>, xs => hd <> xs, Book.tools.fill(dir, tl, recs), tl,
        tools_fill_whole(dir, tl, recs, Eq.and.right(Book.source.whole(M.tool.source(hd)), Laws.tools.whole(tl), all)))

# LAW: a ledger every dependency of which holds its own pin has no open ask
law whole_none_open:
  for ds: List<&2, M.Dep>
  for +all: {Laws.deps.whole(ds) == True{} : Bool}
  {Book.open(ds) == "" : String}

def whole_none_open(ds, all):
  match ds:
    case []:
      {==}
    case +hd <> +tl:
      %Equal.sym(Bool, Book.dep.whole(hd), True{}, Eq.and.left(Book.dep.whole(hd), Laws.deps.whole(tl), all))
        : {Book.open.pick(_, M.dep.name(hd), Book.open(tl)) == "" : String}
      whole_none_open(tl, Eq.and.right(Book.dep.whole(hd), Laws.deps.whole(tl), all))

def Laws.whole_reads_alone(dir, text, pn, name, entry, bin, hub, pubas, pubver, ds, ts, good, wd, wt):
  match pn:
    case L.Pins{+rds, +rts}:
      %Equal.sym(M.Read, M.parse(text), M.Good{M.Manifest{name, entry, bin, hub, pubas, pubver, ds, ts}}, good)
        : {Book.pinned(dir, _, L.Pins{rds, rts}) == M.Good{M.Manifest{name, entry, bin, hub, pubas, pubver, ds, ts}}
          : M.Read}
      %Equal.sym(List<&2, M.Dep>, Book.deps.fill(dir, ds, rds), ds, deps_fill_whole(dir, ds, rds, wd))
        : {Book.settle(M.Manifest{name, entry, bin, hub, pubas, pubver, _, Book.tools.fill(dir, ts, rts)})
          == M.Good{M.Manifest{name, entry, bin, hub, pubas, pubver, ds, ts}} : M.Read}
      %Equal.sym(List<&2, M.Cli>, Book.tools.fill(dir, ts, rts), ts, tools_fill_whole(dir, ts, rts, wt))
        : {Book.settle(M.Manifest{name, entry, bin, hub, pubas, pubver, ds, _})
          == M.Good{M.Manifest{name, entry, bin, hub, pubas, pubver, ds, ts}} : M.Read}
      %Equal.sym(String, Book.open(ds), "", whole_none_open(ds, wd))
        : {Book.settle.go(String.is_empty(_), _, M.Manifest{name, entry, bin, hub, pubas, pubver, ds, ts})
          == M.Good{M.Manifest{name, entry, bin, hub, pubas, pubver, ds, ts}} : M.Read}
      {==}
