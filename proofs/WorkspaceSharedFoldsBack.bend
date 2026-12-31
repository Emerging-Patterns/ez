# proofs of laws/WorkspaceSharedFoldsBack.bend
import Base
import ../src/check/eq.bend as Eq
import ../src/check/str.bend as S
import ../src/ledger/manifest.bend as M
import ../src/pkg/path.bend as P
import ../src/ws/shared.bend as Sh
import ../src/ws/joint.bend as J
import ../src/ws/folded.bend as Fold
import ../laws/WorkspaceSharedFoldsBack.bend as Laws
import ../laws/PathThereAndBack.bend as LP
import ./PathThereAndBack.bend as PP
import ../laws/defs/FoldsBack.bend as D

# LAW: a bit is itself
law bit_self:
  for b: Bool
  {J.bit.eq(b, b) == True{} : Bool}

def bit_self(b):
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

# LAW: so is a string, as a rewrite takes it
law self:
  for +s: String
  {String.eq(s, s) == True{} : Bool}

def self(s):
  Eq.string_eq_self(s)

# LAW: and a source
law source_self:
  for src: M.Source
  {J.source.eq(src, src) == True{} : Bool}

def source_self(src):
  match src:
    case M.Hub{+nv}:
      self(nv)
    case M.Git{+url, +rev, +tag, +root, +nar, +vend}:
      %Equal.sym(Bool, String.eq(url, url), True{}, self(url))
        : {Bool.and(Bool.and(Bool.and(_, String.eq(rev, rev)), Bool.and(String.eq(tag, tag), String.eq(root, root))),
          Bool.and(String.eq(nar, nar), J.bit.eq(vend, vend))) == True{} : Bool}
      %Equal.sym(Bool, String.eq(rev, rev), True{}, self(rev))
        : {Bool.and(Bool.and(Bool.and(True{}, _), Bool.and(String.eq(tag, tag), String.eq(root, root))),
          Bool.and(String.eq(nar, nar), J.bit.eq(vend, vend))) == True{} : Bool}
      %Equal.sym(Bool, String.eq(tag, tag), True{}, self(tag))
        : {Bool.and(Bool.and(_, String.eq(root, root)), Bool.and(String.eq(nar, nar), J.bit.eq(vend, vend)))
          == True{} : Bool}
      %Equal.sym(Bool, String.eq(root, root), True{}, self(root))
        : {Bool.and(_, Bool.and(String.eq(nar, nar), J.bit.eq(vend, vend))) == True{} : Bool}
      %Equal.sym(Bool, String.eq(nar, nar), True{}, self(nar))
        : {Bool.and(_, J.bit.eq(vend, vend)) == True{} : Bool}
      bit_self(vend)
    case M.Member{+path, +nv}:
      %Equal.sym(Bool, String.eq(path, path), True{}, self(path))
        : {Bool.and(_, String.eq(nv, nv)) == True{} : Bool}
      self(nv)

# LAW: and a dependency
law dep_self:
  for dep: M.Dep
  {J.dep.eq(dep, dep) == True{} : Bool}

def dep_self(dep):
  match dep:
    case M.Dep{+name, +hash, +entry, +src}:
      %Equal.sym(Bool, String.eq(name, name), True{}, self(name))
        : {Bool.and(Bool.and(_, String.eq(hash, hash)), Bool.and(String.eq(entry, entry), J.source.eq(src, src)))
          == True{} : Bool}
      %Equal.sym(Bool, String.eq(hash, hash), True{}, self(hash))
        : {Bool.and(_, Bool.and(String.eq(entry, entry), J.source.eq(src, src))) == True{} : Bool}
      %Equal.sym(Bool, String.eq(entry, entry), True{}, self(entry))
        : {Bool.and(_, J.source.eq(src, src)) == True{} : Bool}
      source_self(src)

# LAW: two noes are a yes
law not_not:
  for b: Bool
  for +e: {Bool.not(Bool.not(b)) == True{} : Bool}
  {b == True{} : Bool}

def not_not(b, e):
  match b:
    case True{}:
      {==}
    case False{}:
      e

# LAW: the entry found under a shared name has that name
law name_found:
  for ds: List<&2, M.Dep>
  for +name: String
  for +has: {Sh.has(ds, name) == True{} : Bool}
  {M.dep.name(M.find(ds, name)) == name : String}

# once it is known whether the first entry is it
law name_found.arm:
  for +n: String
  for +h: String
  for +e: String
  for +src: M.Source
  for +rest: M.Dep
  for +name: String
  for +more: Bool
  for b: Bool
  for +eb: {String.eq(n, name) == b : Bool}
  for +has: {Bool.or(b, more) == True{} : Bool}
  for ih: {more == True{} : Bool} -> {M.dep.name(rest) == name : String}
  {M.dep.name(M.find.pick(b, M.Dep{n, h, e, src}, rest)) == name : String}

def name_found.arm(n, _h, _e, _src, _rest, name, _more, b, eb, has, ih):
  match b:
    case True{}:
      S.string_eq_true(n, name, eb)
    case False{}:
      ih(has)

def name_found(ds, name, has):
  match ds:
    case []:
      Eq.bit.absurd(&2, {M.dep.name(M.find([], name)) == name : String}, has)
    case M.Dep{+n, +h, +e, +src} <> +tl:
      name_found.arm(n, h, e, src, M.find(tl, name), name, Sh.has(tl, name), String.eq(n, name), {==}, has,
        x => name_found(tl, name, x))

# LAW: and its repository is the same there and back
law round_found:
  for ds: List<&2, M.Dep>
  for +dir: String
  for +name: String
  for +has: {Sh.has(ds, name) == True{} : Bool}
  for +round: {D.rounds(dir, ds) == True{} : Bool}
  {D.round.src(dir, M.source.dep(M.find(ds, name))) == True{} : Bool}

# once it is known whether the first entry is it
law round_found.arm:
  for +dep: M.Dep
  for +rest: M.Dep
  for +dir: String
  for +more: Bool
  for b: Bool
  for +has: {Bool.or(b, more) == True{} : Bool}
  for +here: {D.round.src(dir, M.source.dep(dep)) == True{} : Bool}
  for ih: {more == True{} : Bool} -> {D.round.src(dir, M.source.dep(rest)) == True{} : Bool}
  {D.round.src(dir, M.source.dep(M.find.pick(b, dep, rest))) == True{} : Bool}

def round_found.arm(_dep, _rest, _dir, _more, b, has, here, ih):
  match b:
    case True{}:
      here
    case False{}:
      ih(has)

def round_found(ds, dir, name, has, round):
  match ds:
    case []:
      {==}
    case M.Dep{+n, +h, +e, +src} <> +tl:
      +one = Eq.and.left(D.round.src(dir, src), D.rounds(dir, tl), round)
      round_found.arm(M.Dep{n, h, e, src}, M.find(tl, name), dir, Sh.has(tl, name), String.eq(n, name), has, one,
        x => round_found(tl, dir, name, x, Eq.and.right(D.round.src(dir, src), D.rounds(dir, tl), round)))

# LAW: a source written from the root into `dir` and read there is what the
# root read
law source_reads:
  for src: M.Source
  for +dir: String
  for +round: {D.round.src(dir, src) == True{} : Bool}
  {J.source.at(dir, Sh.source.from(dir, src)) == J.source.at("", src) : M.Source}

def source_reads(src, dir, round):
  match src:
    case M.Hub{_nv}:
      {==}
    case M.Git{+url, +rev, +tag, +root, +nar, +vend}:
      Equal.cong(String, M.Source, x => M.Git{x, rev, tag, root, nar, vend},
        P.anchor(dir, P.back(dir, P.anchor("", url))), P.anchor("", url),
        S.string_eq_true(P.anchor(dir, P.back(dir, P.anchor("", url))), P.anchor("", url), round))
    case M.Member{_path, _nv}:
      {==}

# LAW: and so an entry written there under its name
law entry_reads:
  for entry: M.Dep
  for +dir: String
  for +name: String
  for +named: {M.dep.name(entry) == name : String}
  for +round: {D.round.src(dir, M.source.dep(entry)) == True{} : Bool}
  {J.dep.at(dir, Sh.from(dir, name, entry)) == J.dep.at("", entry) : M.Dep}

def entry_reads(entry, dir, name, named, round):
  match entry:
    case M.Dep{+n, +h, +e, +src}:
      %Equal.sym(String, n, name, named)
        : {M.Dep{name, h, e, J.source.at(dir, Sh.source.from(dir, src))}
          == M.Dep{_, h, e, J.source.at("", src)} : M.Dep}
      Equal.cong(M.Source, M.Dep, x => M.Dep{name, h, e, x},
        J.source.at(dir, Sh.source.from(dir, src)), J.source.at("", src), source_reads(src, dir, round))

# LAW: a section asks for what itself asks for
law decl_self:
  for +dep: M.Dep
  {Fold.same.decl(dep, dep) == True{} : Bool}

def decl_self(dep):
  dep_self(Fold.declared(dep))

# LAW: a section folded or not, written out, asks for what it asked for
law section.arm:
  for +shared: List<&2, M.Dep>
  for +dir: String
  for +dep: M.Dep
  for b: Bool
  for +eb: {Fold.stays(shared, dir, dep) == b : Bool}
  for +took: Bool
  for +plan: {Sh.takes(shared, dep) == False{} : Bool}
  for +round: {D.rounds(dir, shared) == True{} : Bool}
  {Fold.same.decl(J.dep.at(dir, dep),
      J.dep.at(dir, Sh.out.dep(shared, dir, Fold.fold.at(Bool.and(took, b), dep)))) == True{} : Bool}

# LAW: a section the plan left as written asks for what it asked for
law section.kept:
  for +shared: List<&2, M.Dep>
  for +dir: String
  for +dep: M.Dep
  for +plan: {Sh.takes(shared, dep) == False{} : Bool}
  {Fold.same.decl(J.dep.at(dir, dep), J.dep.at(dir, Sh.out.dep(shared, dir, dep))) == True{} : Bool}

def section.kept(shared, dir, dep, plan):
  %Equal.sym(Bool, Sh.takes(shared, dep), False{}, plan)
    : {Fold.same.decl(J.dep.at(dir, dep), J.dep.at(dir, Sh.out.at(_, shared, dir, dep))) == True{} : Bool}
  decl_self(J.dep.at(dir, dep))

# LAW: and one folded to `workspace = true`, which the entry then writes out
law section.folded:
  for +shared: List<&2, M.Dep>
  for +dir: String
  for +dep: M.Dep
  for +stays: {Fold.stays(shared, dir, dep) == True{} : Bool}
  for +round: {D.rounds(dir, shared) == True{} : Bool}
  {Fold.same.decl(J.dep.at(dir, dep),
      J.dep.at(dir, Sh.out.dep(shared, dir, Fold.fold.at(True{}, dep)))) == True{} : Bool}

def section.folded(shared, dir, dep, stays, round):
  +name = M.dep.name(dep)
  +entry = M.find(shared, name)
  +held = Eq.and.left(Sh.has(shared, name),
    Bool.not(Fold.differs(J.dep.at(dir, dep), J.dep.at("", entry))), stays)
  +same = not_not(Fold.same.decl(J.dep.at(dir, dep), J.dep.at("", entry)),
    Eq.and.right(Sh.has(shared, name), Bool.not(Fold.differs(J.dep.at(dir, dep), J.dep.at("", entry))), stays))
  +reads = entry_reads(entry, dir, name, name_found(shared, name, held), round_found(shared, dir, name, held, round))
  %Equal.sym(Bool, Sh.has(shared, name), True{}, held)
    : {Fold.same.decl(J.dep.at(dir, dep), J.dep.at(dir, Sh.out.at(_, shared, dir,
        M.Dep{name, "", "", M.Member{"", ""}}))) == True{} : Bool}
  %Equal.sym(M.Dep, J.dep.at(dir, Sh.from(dir, name, entry)), J.dep.at("", entry), reads)
    : {Fold.same.decl(J.dep.at(dir, dep), _) == True{} : Bool}
  same

def section.arm(shared, dir, dep, b, eb, took, plan, round):
  match b:
    case False{}:
      match took:
        case False{}:
          section.kept(shared, dir, dep, plan)
        case True{}:
          section.kept(shared, dir, dep, plan)
    case True{}:
      match took:
        case False{}:
          section.kept(shared, dir, dep, plan)
        case True{}:
          section.folded(shared, dir, dep, eb, round)

def Laws.section_declares_the_same(was, shared, dir, dep, own, key, plan, round):
  section.arm(shared, dir, dep, Fold.stays(shared, dir, dep), {==},
    Fold.taking(Fold.takes.had(was, M.dep.name(dep)), own, String.eq(M.dep.name(dep), key)), plan, round)

def Laws.ledger_declares_the_same(ds, was, shared, dir, own, key, plan, round):
  match ds:
    case []:
      {==}
    case +hd <> +tl:
      +one = Eq.not.true(Sh.takes(shared, hd), Eq.and.left(Bool.not(Sh.takes(shared, hd)), D.written(shared, tl), plan))
      %Equal.sym(Bool,
          Fold.same.decl(J.dep.at(dir, hd),
            J.dep.at(dir, Sh.out.dep(shared, dir, Fold.fold.dep(was, shared, dir, own, key, hd)))),
          True{}, Laws.section_declares_the_same(was, shared, dir, hd, own, key, one, round))
        : {Bool.and(_, D.alike(dir, tl, Sh.out.deps(shared, dir, Fold.fold.deps(was, shared, dir, own, key, tl))))
          == True{} : Bool}
      Laws.ledger_declares_the_same(tl, was, shared, dir, own, key,
        Eq.and.right(Bool.not(Sh.takes(shared, hd)), D.written(shared, tl), plan), round)

def Laws.path_entry_rounds(dir, url, rev, tag, root, nar, vend, names, rel, kept, way):
  %Equal.sym(String, P.anchor(dir, P.back(dir, P.anchor("", url))), P.anchor("", url),
      LP.there_and_back(dir, url, names, rel, kept, way))
    : {String.eq(_, P.anchor("", url)) == True{} : Bool}
  self(P.anchor("", url))
