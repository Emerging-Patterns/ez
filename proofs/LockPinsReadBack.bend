# proofs of laws/LockPinsReadBack.bend
import Base
import ../src/check/eq.bend as Eq
import ../src/check/str.bend as Str
import ../src/toml/toml.bend as T
import ../src/pkg/path.bend as Path
import ../src/ledger/manifest.bend as M
import ../src/lock/lock.bend as L
import ../src/lock/book.bend as Book
import ../laws/defs/SectionsGivenOnce.bend as D1
import ../laws/defs/WorldAfterLock.bend as D2
import ../laws/AskReadsWithItsPin.bend as Laws1
import ../laws/OldLedgerReadsAlone.bend as Laws2
import ../laws/LockPinsReadBack.bend as Laws
import ./AskReadsWithItsPin.bend as PAskReadsWithItsPin
import ./OldLedgerReadsAlone.bend as POldLedgerReadsAlone
import ./lemmas/LockPinRows.bend as M1
import ./lemmas/RenderedLedgerRows.bend as M2

def Laws.names_hold_no_dep(ns, cs, _pn):
  match ns cs:
    case Nil{} Nil{}:
      {==}
    case Nil{} Con{_hc, _tc}:
      {==}
    case Con{_hd, _tl} Nil{}:
      {==}
    case Con{_hd, _tl} Con{_hc, _tc}:
      {==}

def Laws.names_hold_no_tool(ns, cs, _pn):
  match ns cs:
    case Nil{} Nil{}:
      {==}
    case Nil{} Con{_hc, _tc}:
      {==}
    case Con{_hd, _tl} Nil{}:
      {==}
    case Con{_hd, _tl} Con{_hc, _tc}:
      {==}

# ---------------------------------------------------------------------------
# a source as a lock's table gives it back

def dep.src.back(src: M.Source) -> M.Source:
  match src:
    case M.Hub{nv}:
      M.Hub{nv}
    case M.Git{+url, rev, tag, +root, nar, _vend}:
      M.source.named("", M1.git.back(url, rev, tag, root, nar))
    case M.Member{path, nv}:
      M.Member{path, nv}

# a dependency's record ahead of the rest. A workspace member has none.
def pin.put(dep: M.Dep, rest: List<&2, M.Dep>) -> List<&2, M.Dep>:
  M.Dep{name, hash, entry, src} = dep
  match src:
    case M.Hub{nv}:
      M.Dep{name, hash, entry, M.Hub{nv}} <> rest
    case M.Git{url, rev, tag, root, nar, vend}:
      M.Dep{name, hash, entry, dep.src.back(M.Git{url, rev, tag, root, nar, vend})} <> rest
    case M.Member{_path, _nv}:
      rest

# LAW: a dependency's table, ahead of other tables, reads as its record ahead
# of theirs
law sect_read:
  for dep: M.Dep
  for +xs: List<&2, T.Sect>
  for +ys: List<&2, T.Sect>
  {M.deps(List.append(&2, T.Sect, L.dep.sect(dep, xs), ys)) == pin.put(dep, M.deps(List.append(&2, T.Sect, xs, ys)))
    : List<&2, M.Dep>}

def sect_read(dep, xs, ys):
  match dep:
    case M.Dep{+n, +h, +en, src}:
      match src:
        case M.Hub{+nv}:
          +rest = M.deps(List.append(&2, T.Sect, xs, ys))
          %Equal.sym(Bool, String.starts_with(n, ""), True{}, Eq.starts_nil(n))
            : {M.deps.put(_, T.Sect{"deps." ++ n, L.dep.pairs(h, en, M.Hub{nv})}, rest)
              == M.Dep{n, h, en, M.Hub{nv}} <> rest : List<&2, M.Dep>}
          %Equal.sym(M.Dep, M.dep_of("deps." ++ n, L.dep.pairs(h, en, M.Hub{nv})), M.Dep{n, h, en, M.Hub{nv}},
            M1.dep_hub_back(n, h, en, nv))
            : {_ <> rest == M.Dep{n, h, en, M.Hub{nv}} <> rest : List<&2, M.Dep>}
          {==}
        case M.Git{+url, +rev, +tag, +root, +nar, +vend}:
          +rest = M.deps(List.append(&2, T.Sect, xs, ys))
          +back : M.Dep = M.Dep{n, h, en, M.source.named("", M1.git.back(url, rev, tag, root, nar))}
          %Equal.sym(Bool, String.starts_with(n, ""), True{}, Eq.starts_nil(n))
            : {M.deps.put(_, T.Sect{"deps." ++ n, L.dep.pairs(h, en, M.Git{url, rev, tag, root, nar, vend})}, rest)
              == back <> rest : List<&2, M.Dep>}
          %Equal.sym(M.Dep, M.dep_of("deps." ++ n, L.dep.pairs(h, en, M.Git{url, rev, tag, root, nar, vend})), back,
            M1.dep_git_back(n, h, en, url, rev, tag, root, nar, vend))
            : {_ <> rest == back <> rest : List<&2, M.Dep>}
          {==}
        case M.Member{_path, _nv}:
          {==}

# LAW: a git source that names its repo is given back whole, but for
# `vendor`
law git_back_whole:
  for +url: String
  for +rev: String
  for +tag: String
  for +root: String
  for +nar: String
  for eu: {String.is_empty(url) == False{} : Bool}
  {M1.git.back(url, rev, tag, M.root.or(root), nar) == M.Git{url, rev, tag, M.root.or(root), nar, False{}} : M.Source}

def git_back_whole(url, rev, tag, root, nar, eu):
  %Equal.sym(Bool, String.is_empty(url), False{}, eu)
    : {M.source.go(_, url, rev, tag, M.root.or(M.root.or(root)), nar, False{})
      == M.Git{url, rev, tag, M.root.or(root), nar, False{}} : M.Source}
  %Equal.sym(String, M.root.or(M.root.or(root)), M.root.or(root), M1.root_or_again(root))
    : {M.Git{url, rev, tag, _, nar, False{}} == M.Git{url, rev, tag, M.root.or(root), nar, False{}} : M.Source}
  {==}

# what a git ask and a record are compared on after the repo. Proof
# vocabulary.
def rest.answers(+rev: String, +root: String, +nar: String, +rrev: String, +rroot: String, +rnar: String) -> Bool:
  Bool.and(Book.same.if(rev, rrev), Bool.and(Book.same.root(root, rroot), Book.same.if(nar, rnar)))

# LAW: a record that answers an ask still does when a lock gives it back
# under the ask's own repo and tag
law answers_back:
  for +dir: String
  for +url: String
  for +rev: String
  for +tag: String
  for +root: String
  for +nar: String
  for +vend: Bool
  for +rurl: String
  for +rrev: String
  for +rtag: String
  for +rroot: String
  for +rnar: String
  for +rvend: Bool
  for +ea: {Book.source.answers(dir, M.Git{url, rev, tag, root, nar, vend}, M.Git{rurl, rrev, rtag, rroot, rnar, rvend})
    == True{} : Bool}
  {Book.source.answers("", M.Git{url, rev, tag, root, nar, vend},
      M.Git{url, rrev, tag, M.root.or(rroot), rnar, False{}})
    == True{} : Bool}

def answers_back(dir, url, rev, tag, root, nar, _vend, rurl, rrev, rtag, rroot, rnar, _rvend, ea):
  +l2 = Bool.and(String.eq(tag, rtag), rest.answers(rev, root, nar, rrev, rroot, rnar))
  +l1 = Bool.and(Book.same.url(dir, url, rurl), l2)
  +named = Eq.and.left(Bool.not(String.is_empty(url)), l1, ea)
  +rest = Eq.and.right(String.eq(tag, rtag), rest.answers(rev, root, nar, rrev, rroot, rnar),
    Eq.and.right(Book.same.url(dir, url, rurl), l2, Eq.and.right(Bool.not(String.is_empty(url)), l1, ea)))
  %Equal.sym(Bool, Bool.not(String.is_empty(url)), True{}, named)
    : {Bool.and(_, Bool.and(Book.same.url("", url, url), Bool.and(String.eq(tag, tag),
        rest.answers(rev, root, nar, rrev, M.root.or(rroot), rnar)))) == True{} : Bool}
  %Equal.sym(Bool, Book.same.url("", url, url), True{}, Eq.string_eq_self(Path.anchor("", url)))
    : {Bool.and(_, Bool.and(String.eq(tag, tag), rest.answers(rev, root, nar, rrev, M.root.or(rroot), rnar)))
      == True{} : Bool}
  %Equal.sym(Bool, String.eq(tag, tag), True{}, Eq.string_eq_self(tag))
    : {Bool.and(_, rest.answers(rev, root, nar, rrev, M.root.or(rroot), rnar)) == True{} : Bool}
  %Equal.sym(String, M.root.or(M.root.or(rroot)), M.root.or(rroot), M1.root_or_again(rroot))
    : {Bool.and(Book.same.if(rev, rrev), Bool.and(Bool.or(String.eq(M.root.or(root), "."),
        String.eq(M.root.or(root), _)), Book.same.if(nar, rnar))) == True{} : Bool}
  rest

# ---------------------------------------------------------------------------
# the dependencies

# LAW: what a record of another name says changes nothing
law fill_skip:
  for +dir: String
  for ds: List<&2, M.Dep>
  for +name: String
  for +hash: String
  for +entry: String
  for +src: M.Source
  for +recs: List<&2, M.Dep>
  for +off: {D1.deps.miss(ds, name) == True{} : Bool}
  {Book.deps.fill(dir, ds, M.Dep{name, hash, entry, src} <> recs) == Book.deps.fill(dir, ds, recs) : List<&2, M.Dep>}

def fill_skip(dir, ds, name, hash, entry, src, recs, off):
  match ds:
    case []:
      {==}
    case +hd <> +tl:
      %Equal.sym(Bool, String.eq(name, M.dep.name(hd)), False{}, Eq.not.true(String.eq(name, M.dep.name(hd)),
        Eq.and.left(Bool.not(String.eq(name, M.dep.name(hd))), D1.deps.miss(tl, name), off)))
        : {Book.dep.fill(dir, hd, M.find.pick(_, M.Dep{name, hash, entry, src}, M.find(recs, M.dep.name(hd))))
            <> Book.deps.fill(dir, tl, M.Dep{name, hash, entry, src} <> recs)
          == Book.dep.fill(dir, hd, M.find(recs, M.dep.name(hd))) <> Book.deps.fill(dir, tl, recs) : List<&2, M.Dep>}
      Equal.cong(List<&2, M.Dep>, List<&2, M.Dep>, xs => Book.dep.fill(dir, hd, M.find(recs, M.dep.name(hd))) <> xs,
        Book.deps.fill(dir, tl, M.Dep{name, hash, entry, src} <> recs), Book.deps.fill(dir, tl, recs),
        fill_skip(dir, tl, name, hash, entry, src, recs,
          Eq.and.right(Bool.not(String.eq(name, M.dep.name(hd))), D1.deps.miss(tl, name), off)))

# LAW: and so for the record of a pinned dependency
law fill_put:
  for +ds: List<&2, M.Dep>
  for dep: M.Dep
  for +recs: List<&2, M.Dep>
  for +off: {D1.deps.miss(ds, M.dep.name(dep)) == True{} : Bool}
  {Book.deps.fill("", ds, pin.put(dep, recs)) == Book.deps.fill("", ds, recs) : List<&2, M.Dep>}

def fill_put(ds, dep, recs, off):
  match dep:
    case M.Dep{+n, +h, +en, src}:
      match src:
        case M.Hub{+nv}:
          fill_skip("", ds, n, h, en, M.Hub{nv}, recs, off)
        case M.Git{+url, +rev, +tag, +root, +nar, +vend}:
          fill_skip("", ds, n, h, en, dep.src.back(M.Git{url, rev, tag, root, nar, vend}), recs, off)
        case M.Member{_path, _nv}:
          {==}

# LAW: an ask with no pin of its own that a record answers is joined with it
law fill_joins:
  for +dir: String
  for +asked: M.Dep
  for +rec: M.Dep
  for ew: {Book.dep.whole(asked) == False{} : Bool}
  for ea: {Book.dep.answers(dir, asked, rec) == True{} : Bool}
  {Book.dep.fill(dir, asked, rec) == Book.dep.join(asked, rec) : M.Dep}

def fill_joins(dir, asked, rec, ew, ea):
  %Equal.sym(Bool, Book.dep.whole(asked), False{}, ew)
    : {Book.dep.pick(Bool.and(Bool.not(_), Book.dep.answers(dir, asked, rec)), asked, rec) == Book.dep.join(asked, rec)
      : M.Dep}
  %Equal.sym(Bool, Book.dep.answers(dir, asked, rec), True{}, ea)
    : {Book.dep.pick(_, asked, rec) == Book.dep.join(asked, rec) : M.Dep}
  {==}

# LAW: a record whose source answers nothing answers no ask
law unanswered_src:
  for +dir: String
  for +name: String
  for +hash: String
  for +entry: String
  for +src: M.Source
  for +rn: String
  for +rh: String
  for +re: String
  for +rsrc: M.Source
  for no: {Book.source.answers(dir, src, rsrc) == False{} : Bool}
  for +ea: {Book.dep.answers(dir, M.Dep{name, hash, entry, src}, M.Dep{rn, rh, re, rsrc}) == True{} : Bool}
  {True{} == False{} : Bool}

def unanswered_src(dir, _name, _hash, entry, src, _rn, rh, re, rsrc, no, ea):
  Equal.trans(Bool, True{}, Book.source.answers(dir, src, rsrc), False{},
    Equal.sym(Bool, Book.source.answers(dir, src, rsrc), True{},
      Eq.and.right(Book.same.if(entry, re), Book.source.answers(dir, src, rsrc),
        Eq.and.right(Bool.not(String.is_empty(rh)),
            Bool.and(Book.same.if(entry, re), Book.source.answers(dir, src, rsrc)),
          ea))),
    no)

# LAW: a record that answers an ask, given back by a lock with another source
# that answers it, still does
law dep_answers_back:
  for +dir: String
  for +name: String
  for +hash: String
  for +entry: String
  for +src: M.Source
  for +rn: String
  for +rh: String
  for +re: String
  for +rsrc: M.Source
  for +n2: String
  for +back: M.Source
  for +ea: {Book.dep.answers(dir, M.Dep{name, hash, entry, src}, M.Dep{rn, rh, re, rsrc}) == True{} : Bool}
  for eb: {Book.source.answers("", src, back) == True{} : Bool}
  {Book.dep.answers("", M.Dep{name, hash, entry, src}, M.Dep{n2, rh, re, back}) == True{} : Bool}

def dep_answers_back(dir, _name, _hash, entry, src, _rn, rh, re, rsrc, _n2, back, ea, eb):
  +l1 = Bool.and(Book.same.if(entry, re), Book.source.answers(dir, src, rsrc))
  Str.and_true(Bool.not(String.is_empty(rh)), Bool.and(Book.same.if(entry, re), Book.source.answers("", src, back)),
    Eq.and.left(Bool.not(String.is_empty(rh)), l1, ea),
    Str.and_true(Book.same.if(entry, re), Book.source.answers("", src, back),
      Eq.and.left(Book.same.if(entry, re), Book.source.answers(dir, src, rsrc),
        Eq.and.right(Bool.not(String.is_empty(rh)), l1, ea)),
      eb))

# whether a joined ask, read again with what the lock then holds, is joined
# the same
def Again(+asked: M.Dep, +rec: M.Dep, +recs: List<&2, M.Dep>) -> Data:
  {Book.dep.fill("", asked, M.find(pin.put(Book.dep.join(asked, rec), recs), M.dep.name(asked)))
    == Book.dep.join(asked, rec) : M.Dep}

# LAW: a hub ask joined with its record is joined the same again
law hub_again:
  for +dir: String
  for +n: String
  for +ah: String
  for +ae: String
  for +an: String
  for +rn: String
  for +rh: String
  for +re: String
  for rsrc: M.Source
  for +recs: List<&2, M.Dep>
  for +ew: {Book.dep.whole(M.Dep{n, ah, ae, M.Hub{an}}) == False{} : Bool}
  for +ea: {Book.dep.answers(dir, M.Dep{n, ah, ae, M.Hub{an}}, M.Dep{rn, rh, re, rsrc}) == True{} : Bool}
  Again(M.Dep{n, ah, ae, M.Hub{an}}, M.Dep{rn, rh, re, rsrc}, recs)

def hub_again(dir, n, ah, ae, an, rn, rh, re, rsrc, recs, ew, ea):
  match rsrc:
    case M.Hub{+nv}:
      +found : M.Dep = M.Dep{n, rh, re, M.Hub{an}}
      +named = Eq.and.right(Book.same.if(ae, re), Book.source.answers(dir, M.Hub{an}, M.Hub{nv}),
        Eq.and.right(Bool.not(String.is_empty(rh)),
          Bool.and(Book.same.if(ae, re), Book.source.answers(dir, M.Hub{an}, M.Hub{nv})), ea))
      %Equal.sym(Bool, String.eq(n, n), True{}, Eq.string_eq_self(n))
        : {Book.dep.fill("", M.Dep{n, ah, ae, M.Hub{an}}, M.find.pick(_, found, M.find(recs, n))) == found : M.Dep}
      fill_joins("", M.Dep{n, ah, ae, M.Hub{an}}, found, ew,
        dep_answers_back(dir, n, ah, ae, M.Hub{an}, rn, rh, re, M.Hub{nv}, n, M.Hub{an}, ea,
          Str.and_true(Bool.not(String.is_empty(an)), String.eq(an, an),
            Eq.and.left(Bool.not(String.is_empty(an)), String.eq(an, nv), named), Eq.string_eq_self(an))))
    case M.Git{+url, +rev, +tag, +root, +nar, +vend}:
      Eq.bit.absurd2(&2, Again(M.Dep{n, ah, ae, M.Hub{an}}, M.Dep{rn, rh, re, M.Git{url, rev, tag, root, nar, vend}},
          recs),
        unanswered_src(dir, n, ah, ae, M.Hub{an}, rn, rh, re, M.Git{url, rev, tag, root, nar, vend}, {==}, ea))
    case M.Member{+path, +nv}:
      Eq.bit.absurd2(&2, Again(M.Dep{n, ah, ae, M.Hub{an}}, M.Dep{rn, rh, re, M.Member{path, nv}}, recs),
        unanswered_src(dir, n, ah, ae, M.Hub{an}, rn, rh, re, M.Member{path, nv}, {==}, ea))

# LAW: and so is a git ask
law git_again:
  for +dir: String
  for +n: String
  for +ah: String
  for +ae: String
  for +url: String
  for +rev: String
  for +tag: String
  for +root: String
  for +nar: String
  for +vend: Bool
  for +rn: String
  for +rh: String
  for +re: String
  for rsrc: M.Source
  for +recs: List<&2, M.Dep>
  for +ew: {Book.dep.whole(M.Dep{n, ah, ae, M.Git{url, rev, tag, root, nar, vend}}) == False{} : Bool}
  for +ea: {Book.dep.answers(dir, M.Dep{n, ah, ae, M.Git{url, rev, tag, root, nar, vend}}, M.Dep{rn, rh, re, rsrc})
    == True{} : Bool}
  Again(M.Dep{n, ah, ae, M.Git{url, rev, tag, root, nar, vend}}, M.Dep{rn, rh, re, rsrc}, recs)

def git_again(dir, n, ah, ae, url, rev, tag, root, nar, vend, rn, rh, re, rsrc, recs, ew, ea):
  match rsrc:
    case M.Hub{+nv}:
      Eq.bit.absurd2(&2, Again(M.Dep{n, ah, ae, M.Git{url, rev, tag, root, nar, vend}}, M.Dep{rn, rh, re, M.Hub{nv}},
          recs),
        unanswered_src(dir, n, ah, ae, M.Git{url, rev, tag, root, nar, vend}, rn, rh, re, M.Hub{nv}, {==}, ea))
    case M.Member{+path, +nv}:
      Eq.bit.absurd2(&2, Again(M.Dep{n, ah, ae, M.Git{url, rev, tag, root, nar, vend}},
          M.Dep{rn, rh, re, M.Member{path, nv}}, recs),
        unanswered_src(dir, n, ah, ae, M.Git{url, rev, tag, root, nar, vend}, rn, rh, re, M.Member{path, nv}, {==}, ea))
    case M.Git{+rurl, +rrev, +rtag, +rroot, +rnar, +rvend}:
      +asked : M.Dep = M.Dep{n, ah, ae, M.Git{url, rev, tag, root, nar, vend}}
      +src : M.Source = M.Git{url, rev, tag, root, nar, vend}
      +rec2 : M.Source = M.Git{rurl, rrev, rtag, rroot, rnar, rvend}
      +back : M.Source = M.Git{url, rrev, tag, M.root.or(rroot), rnar, False{}}
      +goal : M.Dep = M.Dep{n, rh, re, M.Git{url, rrev, tag, M.root.or(rroot), rnar, vend}}
      +es = Eq.and.right(Book.same.if(ae, re), Book.source.answers(dir, src, rec2),
        Eq.and.right(Bool.not(String.is_empty(rh)),
          Bool.and(Book.same.if(ae, re), Book.source.answers(dir, src, rec2)), ea))
      +eu = Eq.not.true(String.is_empty(url), Eq.and.left(Bool.not(String.is_empty(url)),
        Bool.and(Book.same.url(dir, url, rurl), Bool.and(String.eq(tag, rtag),
          rest.answers(rev, root, nar, rrev, rroot, rnar))), es))
      %Equal.sym(M.Source, M1.git.back(url, rrev, tag, M.root.or(rroot), rnar), back,
        git_back_whole(url, rrev, tag, rroot, rnar, eu))
        : {Book.dep.fill("", asked, M.find.at(M.Dep{n, rh, re, M.source.named("", _)}, M.find(recs, n), n)) == goal
          : M.Dep}
      %Equal.sym(Bool, String.eq(n, n), True{}, Eq.string_eq_self(n))
        : {Book.dep.fill("", asked, M.find.pick(_, M.Dep{n, rh, re, back}, M.find(recs, n))) == goal : M.Dep}
      %M1.root_or_again(rroot)
        : {Book.dep.fill("", asked, M.Dep{n, rh, re, back})
          == M.Dep{n, rh, re, M.Git{url, rrev, tag, _, rnar, vend}} : M.Dep}
      fill_joins("", asked, M.Dep{n, rh, re, back}, ew,
        dep_answers_back(dir, n, ah, ae, src, rn, rh, re, rec2, n, back, ea,
          answers_back(dir, url, rev, tag, root, nar, vend, rurl, rrev, rtag, rroot, rnar, rvend, es)))

# LAW: an ask joined with its record, read again with what the lock then
# holds, is joined the same
law joined_again:
  for +dir: String
  for asked: M.Dep
  for rec: M.Dep
  for +recs: List<&2, M.Dep>
  for +ew: {Book.dep.whole(asked) == False{} : Bool}
  for +ea: {Book.dep.answers(dir, asked, rec) == True{} : Bool}
  Again(asked, rec, recs)

def joined_again(dir, asked, rec, recs, ew, ea):
  match asked:
    case M.Dep{+n, +ah, +ae, asrc}:
      match asrc:
        case M.Hub{+an}:
          match rec:
            case M.Dep{+rn, +rh, +re, +rsrc}:
              hub_again(dir, n, ah, ae, an, rn, rh, re, rsrc, recs, ew, ea)
        case M.Git{+url, +rev, +tag, +root, +nar, +vend}:
          match rec:
            case M.Dep{+rn, +rh, +re, +rsrc}:
              git_again(dir, n, ah, ae, url, rev, tag, root, nar, vend, rn, rh, re, rsrc, recs, ew, ea)
        case M.Member{+path, +nv}:
          Eq.bit.absurd2(&2, Again(M.Dep{n, ah, ae, M.Member{path, nv}}, rec, recs), ew)

# LAW: a dependency that is pinned once it is filled is filled the same by
# what the lock then holds, with whether it held its own pin and whether its
# record answers it given
law refilled.arm:
  for +dir: String
  for +hd: M.Dep
  for +rec: M.Dep
  for +recs: List<&2, M.Dep>
  for own: Bool
  for ans: Bool
  for +eo: {Book.dep.whole(hd) == own : Bool}
  for +ea: {Book.dep.answers(dir, hd, rec) == ans : Bool}
  for +pinned: {Book.dep.whole(Book.dep.fill(dir, hd, rec)) == True{} : Bool}
  {Book.dep.fill("", hd, M.find(pin.put(Book.dep.fill(dir, hd, rec), recs), M.dep.name(hd)))
    == Book.dep.fill(dir, hd, rec)
    : M.Dep}

def refilled.arm(dir, hd, rec, recs, own, ans, eo, ea, pinned):
  match own ans:
    case True{} _:
      Equal.trans(M.Dep, Book.dep.fill("", hd, M.find(pin.put(Book.dep.fill(dir, hd, rec), recs), M.dep.name(hd))), hd,
        Book.dep.fill(dir, hd, rec),
        Laws2.whole_dep_alone("", hd, M.find(pin.put(Book.dep.fill(dir, hd, rec), recs), M.dep.name(hd)), eo),
        Equal.sym(M.Dep, Book.dep.fill(dir, hd, rec), hd, Laws2.whole_dep_alone(dir, hd, rec, eo)))
    case False{} True{}:
      %Equal.sym(M.Dep, Book.dep.fill(dir, hd, rec), Book.dep.join(hd, rec), fill_joins(dir, hd, rec, eo, ea))
        : {Book.dep.fill("", hd, M.find(pin.put(_, recs), M.dep.name(hd))) == _ : M.Dep}
      joined_again(dir, hd, rec, recs, eo, ea)
    case False{} False{}:
      Eq.bit.absurd(&2, {Book.dep.fill("", hd, M.find(pin.put(Book.dep.fill(dir, hd, rec), recs), M.dep.name(hd)))
          == Book.dep.fill(dir, hd, rec) : M.Dep},
        Equal.trans(Bool, False{}, Book.dep.whole(hd), True{}, Equal.sym(Bool, Book.dep.whole(hd), False{}, eo),
          Equal.trans(Bool, Book.dep.whole(hd), Book.dep.whole(Book.dep.fill(dir, hd, rec)), True{},
            Equal.cong(M.Dep, Bool, d => Book.dep.whole(d), hd, Book.dep.fill(dir, hd, rec),
              Equal.sym(M.Dep, Book.dep.fill(dir, hd, rec), hd, Laws1.unanswered_open(dir, hd, rec, ea))),
            pinned)))

# LAW: a filled dependency keeps its name
law fill_name:
  for hd: M.Dep
  for rec: M.Dep
  for hit: Bool
  {M.dep.name(Book.dep.pick(hit, hd, rec)) == M.dep.name(hd) : String}

def fill_name(hd, rec, hit):
  match hd rec hit:
    case M.Dep{_n, _h, _e, _s} M.Dep{_rn, _rh, _re, _rs} True{}:
      {==}
    case M.Dep{_n, _h, _e, _s} M.Dep{_rn, _rh, _re, _rs} False{}:
      {==}

# LAW: dependencies that are pinned once they are filled are filled the same
# by what the lock then holds
law deps_refilled:
  for +dir: String
  for ds: List<&2, M.Dep>
  for +recs: List<&2, M.Dep>
  for +ys: List<&2, T.Sect>
  for +none: {M.deps(ys) == [] : List<&2, M.Dep>}
  for +once: {D1.deps.once(ds) == True{} : Bool}
  for +pinned: {Laws2.deps.whole(Book.deps.fill(dir, ds, recs)) == True{} : Bool}
  {Book.deps.fill("", ds, M.deps(List.append(&2, T.Sect, L.dep.sects(Book.deps.fill(dir, ds, recs)), ys)))
    == Book.deps.fill(dir, ds, recs) : List<&2, M.Dep>}

def deps_refilled(dir, ds, recs, ys, none, once, pinned):
  match ds:
    case []:
      {==}
    case +hd <> +tl:
      +rec = M.find(recs, M.dep.name(hd))
      +own = Book.dep.fill(dir, hd, rec)
      +rest = Book.deps.fill(dir, tl, recs)
      +back = M.deps(List.append(&2, T.Sect, L.dep.sects(rest), ys))
      +off = Eq.and.left(D1.deps.miss(tl, M.dep.name(hd)), D1.deps.once(tl), once)
      %Equal.sym(List<&2, M.Dep>, M.deps(List.append(&2, T.Sect, L.dep.sect(own, L.dep.sects(rest)), ys)),
        pin.put(own, back), sect_read(own, L.dep.sects(rest), ys))
        : {Book.dep.fill("", hd, M.find(_, M.dep.name(hd))) <> Book.deps.fill("", tl, _) == own <> rest
          : List<&2, M.Dep>}
      %Equal.sym(M.Dep, Book.dep.fill("", hd, M.find(pin.put(own, back), M.dep.name(hd))), own,
        refilled.arm(dir, hd, rec, back, Book.dep.whole(hd), Book.dep.answers(dir, hd, rec), {==}, {==},
          Eq.and.left(Book.dep.whole(own), Laws2.deps.whole(rest), pinned)))
        : {_ <> Book.deps.fill("", tl, pin.put(own, back)) == own <> rest : List<&2, M.Dep>}
      %Equal.sym(List<&2, M.Dep>, Book.deps.fill("", tl, pin.put(own, back)), Book.deps.fill("", tl, back),
        fill_put(tl, own, back, Equal.trans(Bool, D1.deps.miss(tl, M.dep.name(own)), D1.deps.miss(tl, M.dep.name(hd)),
          True{}, Equal.cong(String, Bool, nn => D1.deps.miss(tl, nn), M.dep.name(own), M.dep.name(hd),
            fill_name(hd, rec, Book.dep.reads(dir, hd, rec))), off)))
        : {own <> _ == own <> rest : List<&2, M.Dep>}
      Equal.cong(List<&2, M.Dep>, List<&2, M.Dep>, xs => own <> xs, Book.deps.fill("", tl, back), rest,
        deps_refilled(dir, tl, recs, ys, none, Eq.and.right(D1.deps.miss(tl, M.dep.name(hd)), D1.deps.once(tl), once),
          Eq.and.right(Book.dep.whole(own), Laws2.deps.whole(rest), pinned)))

# ---------------------------------------------------------------------------
# the tools

# a tool's source as a lock's table gives it back
def tool.src.back(src: M.Source) -> M.Source:
  match src:
    case M.Hub{nv}:
      M.Hub{nv}
    case M.Git{+url, rev, tag, +root, nar, _vend}:
      M1.git.back(url, rev, tag, root, nar)
    case M.Member{_path, _nv}:
      M.Hub{""}

# every tool, so
def tools.back(ts: List<&2, M.Cli>) -> List<&2, M.Cli>:
  match ts:
    case []:
      []
    case M.Cli{name, entry, bin, src} <> tl:
      M.Cli{name, entry, bin, tool.src.back(src)} <> tools.back(tl)

# LAW: a tool that names no repo reads back by the hub name it was written
# with, or as one with neither
law tool_hub_back:
  for +n: String
  for +en: String
  for +b: String
  for +nv: String
  {M.tool_of("tools." ++ n, L.tool.pairs(en, b, M.Hub{nv})) == M.Cli{n, en, b, M.Hub{nv}} : M.Cli}

def tool_hub_back(n, en, b, nv):
  %Equal.sym(List<&2, T.Kv>, L.tool.pairs(en, b, M.Hub{nv}), M2.rows.kvs(M2.keep(M2.tool.rows(en, b, M.Hub{nv}))),
    M1.lock_rows([M2.Q{"hub", nv}, M2.Q{"entry", en}, M2.Q{"bin", b}], {==}))
    : {M.tool_of("tools." ++ n, _) == M.Cli{n, en, b, M.Hub{nv}} : M.Cli}
  M2.tool_hub_row(n, en, b, nv)

# LAW: the tools' tables read back as the tools
law tool_sects_read:
  for ts: List<&2, M.Cli>
  {M.tools(L.tool.sects(ts)) == tools.back(ts) : List<&2, M.Cli>}

def tool_sects_read(ts):
  match ts:
    case []:
      {==}
    case M.Cli{+n, +en, +b, src} <> +tl:
      match src:
        case M.Hub{+nv}:
          %Equal.sym(Bool, String.starts_with(n, ""), True{}, Eq.starts_nil(n))
            : {M.tools.put(_, T.Sect{"tools." ++ n, L.tool.pairs(en, b, M.Hub{nv})}, M.tools(L.tool.sects(tl)))
              == M.Cli{n, en, b, M.Hub{nv}} <> tools.back(tl) : List<&2, M.Cli>}
          %Equal.sym(M.Cli, M.tool_of("tools." ++ n, L.tool.pairs(en, b, M.Hub{nv})), M.Cli{n, en, b, M.Hub{nv}},
            tool_hub_back(n, en, b, nv))
            : {_ <> M.tools(L.tool.sects(tl)) == M.Cli{n, en, b, M.Hub{nv}} <> tools.back(tl) : List<&2, M.Cli>}
          Equal.cong(List<&2, M.Cli>, List<&2, M.Cli>, xs => M.Cli{n, en, b, M.Hub{nv}} <> xs,
            M.tools(L.tool.sects(tl)), tools.back(tl), tool_sects_read(tl))
        case M.Member{+path, +nv}:
          %Equal.sym(Bool, String.starts_with(n, ""), True{}, Eq.starts_nil(n))
            : {M.tools.put(_, T.Sect{"tools." ++ n, L.tool.pairs(en, b, M.Member{path, nv})},
                M.tools(L.tool.sects(tl))) == M.Cli{n, en, b, M.Hub{""}} <> tools.back(tl) : List<&2, M.Cli>}
          %Equal.sym(M.Cli, M.tool_of("tools." ++ n, L.tool.pairs(en, b, M.Hub{""})), M.Cli{n, en, b, M.Hub{""}},
            tool_hub_back(n, en, b, ""))
            : {_ <> M.tools(L.tool.sects(tl)) == M.Cli{n, en, b, M.Hub{""}} <> tools.back(tl) : List<&2, M.Cli>}
          Equal.cong(List<&2, M.Cli>, List<&2, M.Cli>, xs => M.Cli{n, en, b, M.Hub{""}} <> xs,
            M.tools(L.tool.sects(tl)), tools.back(tl), tool_sects_read(tl))
        case M.Git{+url, +rev, +tag, +root, +nar, +vend}:
          +back : M.Cli = M.Cli{n, en, b, M1.git.back(url, rev, tag, root, nar)}
          %Equal.sym(Bool, String.starts_with(n, ""), True{}, Eq.starts_nil(n))
            : {M.tools.put(_, T.Sect{"tools." ++ n, L.tool.pairs(en, b, M.Git{url, rev, tag, root, nar, vend})},
                M.tools(L.tool.sects(tl))) == back <> tools.back(tl) : List<&2, M.Cli>}
          %Equal.sym(M.Cli, M.tool_of("tools." ++ n, L.tool.pairs(en, b, M.Git{url, rev, tag, root, nar, vend})), back,
            M1.tool_git_back(n, en, b, url, rev, tag, root, nar, vend))
            : {_ <> M.tools(L.tool.sects(tl)) == back <> tools.back(tl) : List<&2, M.Cli>}
          Equal.cong(List<&2, M.Cli>, List<&2, M.Cli>, xs => back <> xs, M.tools(L.tool.sects(tl)), tools.back(tl),
            tool_sects_read(tl))

# LAW: the dependencies' tables ahead of them hold no tool
law dep_sects_no_tool:
  for ds: List<&2, M.Dep>
  for +ys: List<&2, T.Sect>
  {M.tools(List.append(&2, T.Sect, L.dep.sects(ds), ys)) == M.tools(ys) : List<&2, M.Cli>}

def dep_sects_no_tool(ds, ys):
  match ds:
    case []:
      {==}
    case M.Dep{_n, _h, _e, src} <> +tl:
      match src:
        case M.Hub{_nv}:
          dep_sects_no_tool(tl, ys)
        case M.Git{_url, _rev, _tag, _root, _nar, _vend}:
          dep_sects_no_tool(tl, ys)
        case M.Member{_path, _nv}:
          dep_sects_no_tool(tl, ys)

# LAW: and the tools' hold no dependency
law tool_sects_no_dep:
  for ts: List<&2, M.Cli>
  {M.deps(L.tool.sects(ts)) == [] : List<&2, M.Dep>}

def tool_sects_no_dep(ts):
  match ts:
    case []:
      {==}
    case M.Cli{_n, _e, _b, _src} <> +tl:
      tool_sects_no_dep(tl)

# LAW: a tool that does not read with a record does not read with its own
law own_unread:
  for src: M.Source
  {Book.tool.pick(Book.tool.reads("", src, tool.src.back(src)), src, tool.src.back(src)) == src : M.Source}

# LAW: with whether it names a repo given, and whether it holds its pin
law git_own_unread:
  for +dir: String
  for +url: String
  for +rev: String
  for +tag: String
  for +root: String
  for +nar: String
  for +vend: Bool
  for bare: Bool
  for whole: Bool
  for +eb: {String.is_empty(url) == bare : Bool}
  for +ew: {Book.source.whole(M.Git{url, rev, tag, root, nar, vend}) == whole : Bool}
  {Book.tool.reads(dir, M.Git{url, rev, tag, root, nar, vend},
    M.source.go(bare, url, rev, tag, M.root.or(root), nar, False{})) == False{} : Bool}

def git_own_unread(dir, url, rev, tag, root, nar, vend, bare, whole, _eb, ew):
  match bare whole:
    case True{} _:
      Str.and_false(Bool.not(Book.source.whole(M.Git{url, rev, tag, root, nar, vend})))
    case False{} True{}:
      %Equal.sym(Bool, Book.source.whole(M.Git{url, rev, tag, root, nar, vend}), True{}, ew)
        : {Bool.and(Bool.not(_), Bool.and(_, Book.source.answers(dir, M.Git{url, rev, tag, root, nar, vend},
            M.Git{url, rev, tag, M.root.or(root), nar, False{}}))) == False{} : Bool}
      {==}
    case False{} False{}:
      %Equal.sym(Bool, Book.source.whole(M.Git{url, rev, tag, root, nar, vend}), False{}, ew)
        : {Bool.and(Bool.not(_), Bool.and(_, Book.source.answers(dir, M.Git{url, rev, tag, root, nar, vend},
            M.Git{url, rev, tag, M.root.or(root), nar, False{}}))) == False{} : Bool}
      {==}

def own_unread(src):
  match src:
    case M.Hub{_nv}:
      {==}
    case M.Member{_path, _nv}:
      {==}
    case M.Git{+url, +rev, +tag, +root, +nar, +vend}:
      +own : M.Source = M.Git{url, rev, tag, root, nar, vend}
      %Equal.sym(Bool, Book.tool.reads("", own, M1.git.back(url, rev, tag, root, nar)), False{},
        git_own_unread("", url, rev, tag, root, nar, vend, String.is_empty(url), Book.source.whole(own), {==}, {==}))
        : {Book.tool.pick(_, own, M1.git.back(url, rev, tag, root, nar)) == own : M.Source}
      {==}

# LAW: a tool's source filled from its record is filled the same from what
# the lock then holds, with whether it read with the record given
law src_refilled:
  for +dir: String
  for src: M.Source
  for rec: M.Source
  for hit: Bool
  for +eh: {Book.tool.reads(dir, src, rec) == hit : Bool}
  {Book.tool.pick(Book.tool.reads("", src, tool.src.back(Book.tool.pick(hit, src, rec))), src,
    tool.src.back(Book.tool.pick(hit, src, rec))) == Book.tool.pick(hit, src, rec) : M.Source}

# LAW: a git source that read with a git record
law git_refilled:
  for +dir: String
  for +url: String
  for +rev: String
  for +tag: String
  for +root: String
  for +nar: String
  for +vend: Bool
  for +rurl: String
  for +rrev: String
  for +rtag: String
  for +rroot: String
  for +rnar: String
  for +rvend: Bool
  for +eh: {Book.tool.reads(dir, M.Git{url, rev, tag, root, nar, vend}, M.Git{rurl, rrev, rtag, rroot, rnar, rvend})
    == True{} : Bool}
  {Book.tool.pick(Book.tool.reads("", M.Git{url, rev, tag, root, nar, vend},
      M1.git.back(url, rrev, tag, M.root.or(rroot), rnar)), M.Git{url, rev, tag, root, nar, vend},
      M1.git.back(url, rrev, tag, M.root.or(rroot), rnar))
    == M.Git{url, rrev, tag, M.root.or(rroot), rnar, vend} : M.Source}

def git_refilled(dir, url, rev, tag, root, nar, vend, rurl, rrev, rtag, rroot, rnar, rvend, eh):
  +src : M.Source = M.Git{url, rev, tag, root, nar, vend}
  +rec : M.Source = M.Git{rurl, rrev, rtag, rroot, rnar, rvend}
  +back : M.Source = M.Git{url, rrev, tag, M.root.or(rroot), rnar, False{}}
  +l1 = Bool.and(Book.source.whole(rec), Book.source.answers(dir, src, rec))
  +open = Eq.and.left(Bool.not(Book.source.whole(src)), l1, eh)
  +pin = Eq.and.right(Bool.not(Book.source.whole(src)), l1, eh)
  +es = Eq.and.right(Book.source.whole(rec), Book.source.answers(dir, src, rec), pin)
  +eu = Eq.not.true(String.is_empty(url), Eq.and.left(Bool.not(String.is_empty(url)),
    Bool.and(Book.same.url(dir, url, rurl), Bool.and(String.eq(tag, rtag),
      rest.answers(rev, root, nar, rrev, rroot, rnar))), es))
  %Equal.sym(M.Source, M1.git.back(url, rrev, tag, M.root.or(rroot), rnar), back,
    git_back_whole(url, rrev, tag, rroot, rnar, eu))
    : {Book.tool.pick(Book.tool.reads("", src, _), src, _) == M.Git{url, rrev, tag, M.root.or(rroot), rnar, vend}
      : M.Source}
  %Equal.sym(Bool, Book.tool.reads("", src, back), True{},
    Str.and_true(Bool.not(Book.source.whole(src)),
        Bool.and(Book.source.whole(back), Book.source.answers("", src, back)),
      open, Str.and_true(Book.source.whole(back), Book.source.answers("", src, back),
        Eq.and.left(Book.source.whole(rec), Book.source.answers(dir, src, rec), pin),
        answers_back(dir, url, rev, tag, root, nar, vend, rurl, rrev, rtag, rroot, rnar, rvend, es))))
    : {Book.tool.pick(_, src, back) == M.Git{url, rrev, tag, M.root.or(rroot), rnar, vend} : M.Source}
  %Equal.sym(String, M.root.or(M.root.or(rroot)), M.root.or(rroot), M1.root_or_again(rroot))
    : {M.Git{url, rrev, tag, _, rnar, vend} == M.Git{url, rrev, tag, M.root.or(rroot), rnar, vend} : M.Source}
  {==}

# LAW: a git source reads with no record that is not a git one
law git_needs_git:
  for +dir: String
  for +src: M.Source
  for +rec: M.Source
  for no: {Book.source.answers(dir, src, rec) == False{} : Bool}
  for +eh: {Book.tool.reads(dir, src, rec) == True{} : Bool}
  {True{} == False{} : Bool}

def git_needs_git(dir, src, rec, no, eh):
  Equal.trans(Bool, True{}, Book.source.answers(dir, src, rec), False{},
    Equal.sym(Bool, Book.source.answers(dir, src, rec), True{},
      Eq.and.right(Book.source.whole(rec), Book.source.answers(dir, src, rec),
        Eq.and.right(Bool.not(Book.source.whole(src)),
            Bool.and(Book.source.whole(rec), Book.source.answers(dir, src, rec)),
          eh))), no)

def src_refilled(dir, src, rec, hit, eh):
  match src:
    case M.Hub{+nv}:
      match rec hit:
        case _ True{}:
          Eq.bit.absurd(&2,
              {Book.tool.pick(Book.tool.reads("", M.Hub{nv}, tool.src.back(Book.source.join(M.Hub{nv}, rec))),
              M.Hub{nv}, tool.src.back(Book.source.join(M.Hub{nv}, rec))) == Book.source.join(M.Hub{nv}, rec)
              : M.Source}, eh)
        case _ False{}:
          {==}
    case M.Member{+path, +nv}:
      match rec hit:
        case _ True{}:
          Eq.bit.absurd(&2, {Book.tool.pick(Book.tool.reads("", M.Member{path, nv},
              tool.src.back(Book.source.join(M.Member{path, nv}, rec))), M.Member{path, nv},
              tool.src.back(Book.source.join(M.Member{path, nv}, rec))) == Book.source.join(M.Member{path, nv}, rec)
              : M.Source}, eh)
        case _ False{}:
          {==}
    case M.Git{+url, +rev, +tag, +root, +nar, +vend}:
      match rec hit:
        case _ False{}:
          own_unread(M.Git{url, rev, tag, root, nar, vend})
        case M.Git{+rurl, +rrev, +rtag, +rroot, +rnar, +rvend} True{}:
          git_refilled(dir, url, rev, tag, root, nar, vend, rurl, rrev, rtag, rroot, rnar, rvend, eh)
        case M.Hub{+nv} True{}:
          +src2 : M.Source = M.Git{url, rev, tag, root, nar, vend}
          Eq.bit.absurd2(&2, {Book.tool.pick(Book.tool.reads("", src2, tool.src.back(src2)), src2, tool.src.back(src2))
              == src2 : M.Source}, git_needs_git(dir, src2, M.Hub{nv}, {==}, eh))
        case M.Member{+path, +nv} True{}:
          +src2 : M.Source = M.Git{url, rev, tag, root, nar, vend}
          Eq.bit.absurd2(&2, {Book.tool.pick(Book.tool.reads("", src2, tool.src.back(src2)), src2, tool.src.back(src2))
              == src2 : M.Source}, git_needs_git(dir, src2, M.Member{path, nv}, {==}, eh))

# LAW: what a tool of another name holds changes nothing
law tool_skip:
  for +dir: String
  for ts: List<&2, M.Cli>
  for +name: String
  for +entry: String
  for +bin: String
  for +src: M.Source
  for +recs: List<&2, M.Cli>
  for +off: {D1.tools.miss(ts, name) == True{} : Bool}
  {Book.tools.fill(dir, ts, M.Cli{name, entry, bin, src} <> recs) == Book.tools.fill(dir, ts, recs) : List<&2, M.Cli>}

def tool_skip(dir, ts, name, entry, bin, src, recs, off):
  match ts:
    case []:
      {==}
    case +hd <> +tl:
      +nn = M.tool.name(hd)
      +pin : M.Cli = M.Cli{name, entry, bin, src}
      %Equal.sym(Bool, String.eq(name, nn), False{}, Eq.not.true(String.eq(name, nn),
        Eq.and.left(Bool.not(String.eq(name, nn)), D1.tools.miss(tl, name), off)))
        : {Book.tool.fill(dir, hd, M.tool.find.pick(_, pin, M.tool.find(recs, nn))) <> Book.tools.fill(dir, tl,
            pin <> recs)
          == Book.tool.fill(dir, hd, M.tool.find(recs, nn)) <> Book.tools.fill(dir, tl, recs) : List<&2, M.Cli>}
      Equal.cong(List<&2, M.Cli>, List<&2, M.Cli>, xs => Book.tool.fill(dir, hd, M.tool.find(recs, nn)) <> xs,
        Book.tools.fill(dir, tl, pin <> recs), Book.tools.fill(dir, tl, recs),
        tool_skip(dir, tl, name, entry, bin, src, recs,
          Eq.and.right(Bool.not(String.eq(name, nn)), D1.tools.miss(tl, name), off)))

# LAW: filled tools are filled the same by what the lock then holds
law tools_refilled:
  for +dir: String
  for ts: List<&2, M.Cli>
  for +recs: List<&2, M.Cli>
  for +once: {D1.tools.once(ts) == True{} : Bool}
  {Book.tools.fill("", ts, tools.back(Book.tools.fill(dir, ts, recs))) == Book.tools.fill(dir, ts, recs)
    : List<&2, M.Cli>}

def tools_refilled(dir, ts, recs, once):
  match ts:
    case []:
      {==}
    case M.Cli{+n, +en, +b, +src} <> +tl:
      +rec = M.tool.source(M.tool.find(recs, n))
      +own = Book.tool.pick(Book.tool.reads(dir, src, rec), src, rec)
      +rest = Book.tools.fill(dir, tl, recs)
      +back : M.Cli = M.Cli{n, en, b, tool.src.back(own)}
      %Equal.sym(Bool, String.eq(n, n), True{}, Eq.string_eq_self(n))
        : {Book.tool.fill("", M.Cli{n, en, b, src}, M.tool.find.pick(_, back, M.tool.find(tools.back(rest), n)))
            <> Book.tools.fill("", tl, back <> tools.back(rest)) == M.Cli{n, en, b, own} <> rest : List<&2, M.Cli>}
      %Equal.sym(M.Source, Book.tool.pick(Book.tool.reads("", src, tool.src.back(own)), src, tool.src.back(own)), own,
        src_refilled(dir, src, rec, Book.tool.reads(dir, src, rec), {==}))
        : {M.Cli{n, en, b, _} <> Book.tools.fill("", tl, back <> tools.back(rest)) == M.Cli{n, en, b, own} <> rest
          : List<&2, M.Cli>}
      %Equal.sym(List<&2, M.Cli>, Book.tools.fill("", tl, back <> tools.back(rest)),
          Book.tools.fill("", tl, tools.back(rest)),
        tool_skip("", tl, n, en, b, tool.src.back(own), tools.back(rest),
          Eq.and.left(D1.tools.miss(tl, n), D1.tools.once(tl), once)))
        : {M.Cli{n, en, b, own} <> _ == M.Cli{n, en, b, own} <> rest : List<&2, M.Cli>}
      Equal.cong(List<&2, M.Cli>, List<&2, M.Cli>, xs => M.Cli{n, en, b, own} <> xs,
        Book.tools.fill("", tl, tools.back(rest)), rest,
        tools_refilled(dir, tl, recs, Eq.and.right(D1.tools.miss(tl, n), D1.tools.once(tl), once)))

# ---------------------------------------------------------------------------
# the ledger

# LAW: a ledger with no open ask has every dependency pinned
law none_open_whole:
  for ds: List<&2, M.Dep>
  for +e: {String.is_empty(Book.open(ds)) == True{} : Bool}
  {Laws2.deps.whole(ds) == True{} : Bool}

# LAW: with whether the first is pinned given
law none_open.arm:
  for own: Bool
  for +name: String
  for +tl: List<&2, M.Dep>
  for +e: {String.is_empty(Book.open.pick(own, name, Book.open(tl))) == True{} : Bool}
  for ih: {String.is_empty(Book.open(tl)) == True{} : Bool} -> {Laws2.deps.whole(tl) == True{} : Bool}
  {Bool.and(own, Laws2.deps.whole(tl)) == True{} : Bool}

def none_open.arm(own, _name, _tl, e, ih):
  match own:
    case True{}:
      ih(e)
    case False{}:
      Eq.bit.absurd(&2, {False{} == True{} : Bool}, e)

def none_open_whole(ds, e):
  match ds:
    case []:
      {==}
    case +hd <> +tl:
      none_open.arm(Book.dep.whole(hd), M.dep.name(hd), tl, e, ee => none_open_whole(tl, ee))

# whether a ledger was read
def is_good(led: M.Read) -> Bool:
  match led:
    case M.Bad{_why}:
      False{}
    case M.Good{_mm}:
      True{}

# LAW: asks that settle settle the same beside the lock made from them, with
# whether each dependency was pinned given
law settled_again:
  for +dir: String
  for +name: String
  for +entry: String
  for +bin: String
  for +hub: String
  for +pubas: String
  for +pubver: String
  for +ds: List<&2, M.Dep>
  for +ts: List<&2, M.Cli>
  for +rds: List<&2, M.Dep>
  for +rts: List<&2, M.Cli>
  for +mm: M.Manifest
  for done: Bool
  for +ed: {String.is_empty(Book.open(Book.deps.fill(dir, ds, rds))) == done : Bool}
  for +good: {Book.settle.go(done, Book.open(Book.deps.fill(dir, ds, rds)),
      M.Manifest{name, entry, bin, hub, pubas, pubver,
    Book.deps.fill(dir, ds, rds), Book.tools.fill(dir, ts, rts)}) == M.Good{mm} : M.Read}
  for +od: {D1.deps.once(ds) == True{} : Bool}
  for +ot: {D1.tools.once(ts) == True{} : Bool}
  {Book.pinned("", M.Good{M.Manifest{name, entry, bin, hub, pubas, pubver, ds, ts}}, D2.pins.back(M.Good{mm}))
    == M.Good{mm} : M.Read}

def settled_again(dir, name, entry, bin, hub, pubas, pubver, ds, ts, rds, rts, mm, done, ed, good, od, ot):
  match done:
    case False{}:
      Eq.bit.absurd(&2, {Book.pinned("", M.Good{M.Manifest{name, entry, bin, hub, pubas, pubver, ds, ts}},
          D2.pins.back(M.Good{mm})) == M.Good{mm} : M.Read},
        Equal.cong(M.Read, Bool, r => is_good(r), M.Bad{Book.open(Book.deps.fill(dir, ds, rds))
          ++ " has no hash, and ez.lock.toml holds none for what it asks; run `ez lock`"}, M.Good{mm}, good))
    case True{}:
      +fd = Book.deps.fill(dir, ds, rds)
      +ft = Book.tools.fill(dir, ts, rts)
      +asks : M.Read = M.Good{M.Manifest{name, entry, bin, hub, pubas, pubver, ds, ts}}
      +full : M.Read = M.Good{M.Manifest{name, entry, bin, hub, pubas, pubver, fd, ft}}
      +ys = L.tool.sects(ft)
      %good : {Book.pinned("", asks, D2.pins.back(_)) == _ : M.Read}
      %Equal.sym(List<&2, M.Dep>, Book.deps.fill("", ds, M.deps(List.append(&2, T.Sect, L.dep.sects(fd), ys))), fd,
        deps_refilled(dir, ds, rds, ys, tool_sects_no_dep(ft), od, none_open_whole(fd, ed)))
        : {Book.settle(M.Manifest{name, entry, bin, hub, pubas, pubver, _,
            Book.tools.fill("", ts, M.tools(List.append(&2, T.Sect, L.dep.sects(fd), ys)))}) == full : M.Read}
      %Equal.sym(List<&2, M.Cli>, M.tools(List.append(&2, T.Sect, L.dep.sects(fd), ys)), M.tools(ys),
        dep_sects_no_tool(fd, ys))
        : {Book.settle(M.Manifest{name, entry, bin, hub, pubas, pubver, fd, Book.tools.fill("", ts, _)}) == full
          : M.Read}
      %Equal.sym(List<&2, M.Cli>, M.tools(ys), tools.back(ft), tool_sects_read(ft))
        : {Book.settle(M.Manifest{name, entry, bin, hub, pubas, pubver, fd, Book.tools.fill("", ts, _)}) == full
          : M.Read}
      %Equal.sym(List<&2, M.Cli>, Book.tools.fill("", ts, tools.back(ft)), ft, tools_refilled(dir, ts, rts, ot))
        : {Book.settle(M.Manifest{name, entry, bin, hub, pubas, pubver, fd, _}) == full : M.Read}
      %Equal.sym(Bool, String.is_empty(Book.open(fd)), True{}, ed)
        : {Book.settle.go(_, Book.open(fd), M.Manifest{name, entry, bin, hub, pubas, pubver, fd, ft}) == full
          : M.Read}
      {==}

# LAW: asks that were read settle the same beside the lock made from them
law pinned_again:
  for +dir: String
  for asks: M.Read
  for pn: L.Pins
  for +mm: M.Manifest
  for +good: {Book.pinned(dir, asks, pn) == M.Good{mm} : M.Read}
  for +once: {D1.once(asks) == True{} : Bool}
  {Book.pinned("", asks, D2.pins.back(M.Good{mm})) == M.Good{mm} : M.Read}

def pinned_again(dir, asks, pn, mm, good, once):
  match asks:
    case M.Bad{_why}:
      good
    case M.Good{M.Manifest{+name, +entry, +bin, +hub, +pubas, +pubver, +ds, +ts}}:
      match pn:
        case L.Pins{+rds, +rts}:
          settled_again(dir, name, entry, bin, hub, pubas, pubver, ds, ts, rds, rts, mm,
            String.is_empty(Book.open(Book.deps.fill(dir, ds, rds))), {==}, good,
            Eq.and.left(D1.deps.once(ds), D1.tools.once(ts), once),
            Eq.and.right(D1.deps.once(ds), D1.tools.once(ts), once))

def Laws.relocked_reads(dir, text, pn, mm, good, once):
  pinned_again(dir, M.parse(text), pn, mm, good, once)
