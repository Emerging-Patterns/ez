# the lock's tables of pins, as the ledger's reader gives them back
import Base
import ../../src/check/eq.bend as Eq
import ../../src/check/str.bend as Str
import ../../src/toml/toml.bend as T
import ../../src/ledger/manifest.bend as M
import ../../src/lock/lock.bend as L
import ./RenderedLedgerRows.bend as M1

# LAW: a key the lock writes, or leaves out for having no value, ahead of
# rows that agree, is the row a ledger would write
law kv_row:
  for +key: String
  for +val: String
  for +kvs: List<&2, T.Kv>
  for +rs: List<&2, M1.Row>
  for empty: Bool
  for e: {kvs == M1.rows.kvs(M1.keep(rs)) : List<&2, T.Kv>}
  {List.append(&2, T.Kv, Bool.pick(List<&2, T.Kv>, empty, [], [T.Kv{key, val}]), kvs)
    == M1.rows.kvs(M1.keep.put(empty, M1.Q{key, val}, M1.keep(rs))) : List<&2, T.Kv>}

def kv_row(key, val, kvs, rs, empty, e):
  match empty:
    case True{}:
      e
    case False{}:
      Equal.cong(List<&2, T.Kv>, List<&2, T.Kv>, x => T.Kv{key, val} <> x, kvs, M1.rows.kvs(M1.keep(rs)), e)

# rows as the keys the lock would write for them
def kvs.of(rs: List<&2, M1.Row>) -> List<&2, List<&2, T.Kv>>:
  match rs:
    case []:
      []
    case +r <> t:
      L.kv(M1.row.key(r), M1.row.val(r)) <> kvs.of(t)

# whether every row is one whose value is quoted, as every row of a lock is
def quoted(rs: List<&2, M1.Row>) -> Bool:
  match rs:
    case []:
      True{}
    case M1.Q{_k, _v} <> t:
      quoted(t)
    case M1.B{_k, _v} <> _t:
      False{}

# LAW: the keys a lock writes for a table are the rows a ledger would write
law lock_rows:
  for rs: List<&2, M1.Row>
  for +q: {quoted(rs) == True{} : Bool}
  {List.concat(&2, T.Kv, kvs.of(rs)) == M1.rows.kvs(M1.keep(rs)) : List<&2, T.Kv>}

def lock_rows(rs, q):
  match rs:
    case []:
      {==}
    case M1.Q{+k, +v} <> +t:
      kv_row(k, v, List.concat(&2, T.Kv, kvs.of(t)), t, String.is_empty(v), lock_rows(t, q))
    case M1.B{+k, +v} <> +t:
      Eq.bit.absurd(&2, {List.concat(&2, T.Kv, kvs.of(M1.B{k, v} <> t)) == M1.rows.kvs(M1.keep(M1.B{k, v} <> t))
        : List<&2, T.Kv>}, q)

# LAW: a root, once it reads as `.` when there is none, is not empty
law root_given:
  for +root: String
  {String.is_empty(M.root.or(root)) == False{} : Bool}

def root_given(root):
  match root:
    case SNil{}:
      {==}
    case SCon{_c, _t}:
      {==}

# LAW: so reading it again changes nothing
law root_or_again:
  for +root: String
  {M.root.or(M.root.or(root)) == M.root.or(root) : String}

def root_or_again(root):
  match root:
    case SNil{}:
      {==}
    case SCon{_c, _t}:
      {==}

# a git source as a lock's table gives it back, with whether it names no repo
def git.back(+url: String, rev: String, tag: String, +root: String, nar: String) -> M.Source:
  M.source.go(String.is_empty(url), url, rev, tag, M.root.or(root), nar, False{})

# LAW: a git dependency's table of a lock reads back as the dependency, with
# the source its keys give
law dep_git_back:
  for +n: String
  for +h: String
  for +en: String
  for +url: String
  for +rev: String
  for +tag: String
  for +root: String
  for +nar: String
  for +vend: Bool
  {M.dep_of("deps." ++ n, L.dep.pairs(h, en, M.Git{url, rev, tag, root, nar, vend}))
    == M.Dep{n, h, en, M.source.named("", git.back(url, rev, tag, root, nar))} : M.Dep}

def dep_git_back(n, h, en, url, rev, tag, root, nar, _vend):
  %Equal.sym(List<&2, T.Kv>, L.dep.pairs(h, en, M.Git{url, rev, tag, root, nar, False{}}),
    M1.rows.kvs(M1.keep(M1.dep.rows(h, en, M.Git{url, rev, tag, root, nar, False{}}))),
    lock_rows([M1.Q{"hash", h}, M1.Q{"git", url}, M1.Q{"rev", rev}, M1.Q{"tag", tag}, M1.Q{"root", root},
      M1.Q{"narHash", nar}, M1.Q{"entry", en}], {==}))
    : {M.dep_of("deps." ++ n, _) == M.Dep{n, h, en, M.source.named("", git.back(url, rev, tag, root, nar))}
      : M.Dep}
  M1.dep_git_row(n, h, en, url, rev, tag, root, nar, False{})

# LAW: a hub dependency's reads back as the dependency
law dep_hub_back:
  for +n: String
  for +h: String
  for +en: String
  for +nv: String
  {M.dep_of("deps." ++ n, L.dep.pairs(h, en, M.Hub{nv})) == M.Dep{n, h, en, M.Hub{nv}} : M.Dep}

def dep_hub_back(n, h, en, nv):
  %Equal.sym(List<&2, T.Kv>, L.dep.pairs(h, en, M.Hub{nv}), M1.rows.kvs(M1.keep(M1.dep.rows(h, en, M.Hub{nv}))),
    lock_rows([M1.Q{"hash", h}, M1.Q{"hub", nv}, M1.Q{"entry", en}], {==}))
    : {M.dep_of("deps." ++ n, _) == M.Dep{n, h, en, M.Hub{nv}} : M.Dep}
  M1.dep_hub_row(n, h, en, nv)

# LAW: a source its git keys give is under no hub name
law bare_source:
  for bare: Bool
  for url: String
  for rev: String
  for tag: String
  for root: String
  for nar: String
  for vend: Bool
  {M.source.named("", M.source.go(bare, url, rev, tag, root, nar, vend)) == M.source.go(bare, url, rev, tag, root, nar,
    vend) : M.Source}

def bare_source(bare, _url, _rev, _tag, _root, _nar, _vend):
  match bare:
    case True{}:
      {==}
    case False{}:
      {==}

# LAW: a git tool's reads back as the tool, with the source its keys give
law tool_git_back:
  for +n: String
  for +en: String
  for +b: String
  for +url: String
  for +rev: String
  for +tag: String
  for +root: String
  for +nar: String
  for +vend: Bool
  {M.tool_of("tools." ++ n, L.tool.pairs(en, b, M.Git{url, rev, tag, root, nar, vend}))
    == M.Cli{n, en, b, git.back(url, rev, tag, root, nar)} : M.Cli}

def tool_git_back(n, en, b, url, rev, tag, root, nar, _vend):
  %Equal.sym(List<&2, T.Kv>, L.tool.pairs(en, b, M.Git{url, rev, tag, root, nar, False{}}),
    M1.rows.kvs(M1.keep(M1.tool.rows(en, b, M.Git{url, rev, tag, root, nar, False{}}))),
    lock_rows([M1.Q{"git", url}, M1.Q{"rev", rev}, M1.Q{"tag", tag}, M1.Q{"root", root}, M1.Q{"narHash", nar},
      M1.Q{"entry", en}, M1.Q{"bin", b}], {==}))
    : {M.tool_of("tools." ++ n, _) == M.Cli{n, en, b, git.back(url, rev, tag, root, nar)} : M.Cli}
  %bare_source(String.is_empty(url), url, rev, tag, M.root.or(root), nar, False{})
    : {M.tool_of("tools." ++ n, M1.rows.kvs(M1.keep(M1.tool.rows(en, b, M.Git{url, rev, tag, root, nar, False{}}))))
      == M.Cli{n, en, b, _} : M.Cli}
  M1.tool_git_row(n, en, b, url, rev, tag, root, nar, False{})
