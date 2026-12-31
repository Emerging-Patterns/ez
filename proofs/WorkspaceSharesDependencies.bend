# proofs of laws/WorkspaceSharesDependencies.bend
import Base
import ../src/ledger/manifest.bend as M
import ../src/pkg/pkg.bend as K
import ../src/ws/joint.bend as J
import ../src/ws/shared.bend as Sh
import ../src/ws/workspace.bend as W
import ../laws/WorkspaceSharesDependencies.bend as Laws
import ../src/check/str.bend as Str

def Laws.shared_written_out(shared, root, ms, files, ok):
  %Equal.sym(Bool, String.is_empty(J.shared.why(shared, J.with.root(root, ms))), True{}, ok)
    : {J.shared.go(_, J.shared.why(shared, J.with.root(root, ms)), shared, root, ms, files)
      == J.resolve(Sh.out.manifest(shared, "", root), J.shared.members(shared, ms), files) : J.Joint}
  {==}

def Laws.shared_refused(shared, root, ms, files, no):
  %Equal.sym(Bool, String.is_empty(J.shared.why(shared, J.with.root(root, ms))), False{}, no)
    : {J.shared.go(_, J.shared.why(shared, J.with.root(root, ms)), shared, root, ms, files)
      == J.Clash{J.shared.why(shared, J.with.root(root, ms))} : J.Joint}
  {==}

def Laws.section_taken(shared, dir, dep, hit):
  %Equal.sym(Bool, Sh.takes(shared, dep), True{}, hit)
    : {Sh.out.at(_, shared, dir, dep) == Sh.from(dir, M.dep.name(dep), M.find(shared, M.dep.name(dep))) : M.Dep}
  {==}

def Laws.section_kept(shared, dir, dep, miss):
  %Equal.sym(Bool, Sh.takes(shared, dep), False{}, miss)
    : {Sh.out.at(_, shared, dir, dep) == dep : M.Dep}
  {==}

def Laws.path_from_root(_dir, _url, _rev, _tag, _root, _nar, _vend):
  {==}

# the message a shared name that is a member's is refused with
def both.msg(+dir: List<&2, String>, +name: String) -> String:
  "ez: " ++ name ++ " is both a dependency the workspace shares ([workspace.deps." ++ name ++
    "] in ez.toml) and a workspace member (the [package] name in " ++ J.ledger.at(dir) ++ "); rename one"

def Laws.member_name_refused(shared, dir, name, _ee, _bb, _hh, _pa, _pv, _ds, _ts, ms, named, hit):
  %Equal.sym(Bool, String.is_empty(name), False{}, named)
    : {Sh.first(Bool.pick(String, Bool.and(Bool.not(_), Sh.has(shared, name)), both.msg(dir, name), ""),
        J.shared.both(shared, ms))
      == both.msg(dir, name) : String}
  %Equal.sym(Bool, Sh.has(shared, name), True{}, hit)
    : {Sh.first(Bool.pick(String, _, both.msg(dir, name), ""), J.shared.both(shared, ms)) == both.msg(dir, name)
      : String}
  {==}

def Laws.member_name_free(shared, dir, name, _ee, _bb, _hh, _pa, _pv, _ds, _ts, ms, miss):
  %Equal.sym(Bool, Sh.has(shared, name), False{}, miss)
    : {Sh.first(Bool.pick(String, Bool.and(Bool.not(String.is_empty(name)), _), both.msg(dir, name), ""),
        J.shared.both(shared, ms))
      == J.shared.both(shared, ms) : String}
  %Equal.sym(Bool, Bool.and(Bool.not(String.is_empty(name)), False{}), False{},
    Str.and_false(Bool.not(String.is_empty(name))))
    : {Sh.first(Bool.pick(String, _, both.msg(dir, name), ""), J.shared.both(shared, ms))
      == J.shared.both(shared, ms) : String}
  {==}

def Laws.other_version_refused(shared, dir, dep, rest, off):
  %Equal.sym(Bool, J.shared.differs(shared, W.segs.text(dir), dep), True{}, off)
    : {Sh.first(Bool.pick(String, _, J.shared.odd.why(J.ledger.at(dir), dep, M.find(shared, M.dep.name(dep))), ""),
        J.shared.odd.deps(shared, dir, rest))
      == J.shared.odd.why(J.ledger.at(dir), dep, M.find(shared, M.dep.name(dep))) : String}
  {==}

def Laws.same_version_passes(shared, dir, dep, rest, same):
  %Equal.sym(Bool, J.shared.differs(shared, W.segs.text(dir), dep), False{}, same)
    : {Sh.first(Bool.pick(String, _, J.shared.odd.why(J.ledger.at(dir), dep, M.find(shared, M.dep.name(dep))), ""),
        J.shared.odd.deps(shared, dir, rest))
      == J.shared.odd.deps(shared, dir, rest) : String}
  {==}

def Laws.taken_never_differs(_shared, _dir, _name, _hash, _entry, _path, _nv):
  {==}

# with nothing shared, no section takes an entry
def takes_none(+dep: M.Dep) -> {Sh.takes([], dep) == False{} : Bool}:
  Str.and_false(Sh.bare(dep))

# so every section is left as it is
def deps_none(+dir: String, ds: List<&2, M.Dep>) -> {Sh.out.deps([], dir, ds) == ds : List<&2, M.Dep>}:
  match ds:
    case []:
      {==}
    case +hd <> +tl:
      %Equal.sym(Bool, Sh.takes([], hd), False{}, takes_none(hd))
        : {Sh.out.at(_, [], dir, hd) <> Sh.out.deps([], dir, tl) == hd <> tl : List<&2, M.Dep>}
      %Equal.sym(List<&2, M.Dep>, Sh.out.deps([], dir, tl), tl, deps_none(dir, tl))
        : {hd <> _ == hd <> tl : List<&2, M.Dep>}
      {==}

# and every ledger
def manifest_none(+dir: String, mm: M.Manifest) -> {Sh.out.manifest([], dir, mm) == mm : M.Manifest}:
  match mm:
    case M.Manifest{+name, +entry, +bin, +hub, +pubas, +pubver, +ds, +ts}:
      %Equal.sym(List<&2, M.Dep>, Sh.out.deps([], dir, ds), ds, deps_none(dir, ds))
        : {M.Manifest{name, entry, bin, hub, pubas, pubver, _, ts}
          == M.Manifest{name, entry, bin, hub, pubas, pubver, ds, ts} : M.Manifest}
      {==}

# every member
def members_none(ms: List<&2, J.Member>) -> {J.shared.members([], ms) == ms : List<&2, J.Member>}:
  match ms:
    case []:
      {==}
    case J.Member{+dir, +mm} <> +tl:
      %Equal.sym(M.Manifest, Sh.out.manifest([], W.segs.text(dir), mm), mm, manifest_none(W.segs.text(dir), mm))
        : {J.Member{dir, _} <> J.shared.members([], tl) == J.Member{dir, mm} <> tl : List<&2, J.Member>}
      %Equal.sym(List<&2, J.Member>, J.shared.members([], tl), tl, members_none(tl))
        : {J.Member{dir, mm} <> _ == J.Member{dir, mm} <> tl : List<&2, J.Member>}
      {==}

# no member is named what nothing shares
def both_none(ms: List<&2, J.Member>) -> {J.shared.both([], ms) == "" : String}:
  match ms:
    case []:
      {==}
    case J.Member{+dir, +mm} <> +tl:
      match mm:
        case M.Manifest{+nn, ee, bb, hh, pa, pv, ds, ts}:
          Equal.trans(String, J.shared.both([], J.Member{dir, M.Manifest{nn, ee, bb, hh, pa, pv, ds, ts}} <> tl),
            J.shared.both([], tl), "",
            Laws.member_name_free([], dir, nn, ee, bb, hh, pa, pv, ds, ts, tl, {==}),
            both_none(tl))

# whatever a section says, nothing shared has no other version
def differs_none(+dir: String, +dep: M.Dep) -> {J.shared.differs([], dir, dep) == False{} : Bool}:
  match dep:
    case M.Dep{name, hash, entry, src}:
      match src:
        case M.Hub{nv}:
          {==}
        case M.Git{url, rev, tag, root, nar, vend}:
          {==}
        case M.Member{path, nv}:
          {==}

# so no section of a ledger asks for one
def odd_deps_none(+dir: List<&2, String>, ds: List<&2, M.Dep>) -> {J.shared.odd.deps([], dir, ds) == "" : String}:
  match ds:
    case []:
      {==}
    case +hd <> +tl:
      Equal.trans(String, J.shared.odd.deps([], dir, hd <> tl), J.shared.odd.deps([], dir, tl), "",
        Laws.same_version_passes([], dir, hd, tl, differs_none(W.segs.text(dir), hd)),
        odd_deps_none(dir, tl))

# nor any ledger
def odd_none(ms: List<&2, J.Member>) -> {J.shared.odd([], ms) == "" : String}:
  match ms:
    case []:
      {==}
    case J.Member{+dir, +mm} <> +tl:
      %Equal.sym(String, J.shared.odd.deps([], dir, J.deps.of(mm)), "", odd_deps_none(dir, J.deps.of(mm)))
        : {Sh.first(_, J.shared.odd([], tl)) == "" : String}
      odd_none(tl)

# with nothing shared there is no reason to refuse
def why_none(+ms: List<&2, J.Member>) -> {J.shared.why([], ms) == "" : String}:
  %Equal.sym(String, J.shared.both([], ms), "", both_none(ms))
    : {Bool.pick(String, String.is_empty(_), J.shared.odd([], ms), _) == "" : String}
  odd_none(ms)

def Laws.nothing_shared(root, ms, files):
  +all = J.with.root(root, ms)
  %Equal.sym(String, J.shared.why([], all), "", why_none(all))
    : {J.shared.go(String.is_empty(_), _, [], root, ms, files) == J.resolve(root, ms, files) : J.Joint}
  %Equal.sym(M.Manifest, Sh.out.manifest([], "", root), root, manifest_none("", root))
    : {J.resolve(_, J.shared.members([], ms), files) == J.resolve(root, ms, files) : J.Joint}
  %Equal.sym(List<&2, J.Member>, J.shared.members([], ms), ms, members_none(ms))
    : {J.resolve(root, _, files) == J.resolve(root, ms, files) : J.Joint}
  {==}

def Laws.unused_note_passes(names):
  match names:
    case []:
      {==}
    case hd <> tl:
      Laws.unused_note_passes(tl)

def Laws.unused_listed(dep, rest, ms, none):
  %Equal.sym(Bool, List.is_empty(&2, String, J.users(ms, M.dep.name(dep))), True{}, none)
    : {Bool.pick(List<&2, String>, _, M.dep.name(dep) <> J.unused(rest, ms), J.unused(rest, ms))
      == M.dep.name(dep) <> J.unused(rest, ms) : List<&2, String>}
  {==}

def Laws.used_passed(dep, rest, ms, some):
  %Equal.sym(Bool, List.is_empty(&2, String, J.users(ms, M.dep.name(dep))), False{}, some)
    : {Bool.pick(List<&2, String>, _, M.dep.name(dep) <> J.unused(rest, ms), J.unused(rest, ms))
      == J.unused(rest, ms) : List<&2, String>}
  {==}
