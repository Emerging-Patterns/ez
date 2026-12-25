# proofs of laws/RootLockAnswersMembers.bend
import Base
import ../src/check/eq.bend as Eq
import ../src/check/str.bend as Str
import ../src/pkg/path.bend as Path
import ../src/toml/toml.bend as T
import ../src/lock/lock.bend as L
import ../src/lock/book.bend as Book
import ../src/ws/workspace.bend as WWorkspace
import ../src/ws/joint.bend as J
import ../laws/NormIsIdempotent.bend as Laws1
import ../laws/RootLockAnswersMembers.bend as Laws
import ./NormIsIdempotent.bend as PNormIsIdempotent

def Laws.member_answered(dir, url, tag, rev, root, nar, _vend, prev, proot, pnar, _pvend, named, sr, st, sn):
  +seen = Path.anchor(dir, url)
  %Equal.sym(Bool, String.is_empty(url), False{}, named)
    : {Bool.and(Bool.not(_), Bool.and(String.eq(seen, Path.anchor("", seen)), Bool.and(String.eq(tag, tag),
        Bool.and(Book.same.if(rev, prev), Bool.and(Book.same.root(root, proot), Book.same.if(nar, pnar))))))
      == True{} : Bool}
  %Equal.sym(String, Path.anchor("", seen), seen, Laws1.anchor_settled(dir, url))
    : {Bool.and(String.eq(seen, _), Bool.and(String.eq(tag, tag),
        Bool.and(Book.same.if(rev, prev), Bool.and(Book.same.root(root, proot), Book.same.if(nar, pnar)))))
      == True{} : Bool}
  Str.and_true(String.eq(seen, seen), Bool.and(String.eq(tag, tag),
      Bool.and(Book.same.if(rev, prev), Bool.and(Book.same.root(root, proot), Book.same.if(nar, pnar)))),
    Eq.string_eq_self(seen),
    Str.and_true(String.eq(tag, tag),
      Bool.and(Book.same.if(rev, prev), Bool.and(Book.same.root(root, proot), Book.same.if(nar, pnar))),
      Eq.string_eq_self(tag),
      Str.and_true(Book.same.if(rev, prev), Bool.and(Book.same.root(root, proot), Book.same.if(nar, pnar)), sr,
        Str.and_true(Book.same.root(root, proot), Book.same.if(nar, pnar), st, sn))))

def Laws.member_hub_answered(_dir, nv, named):
  Str.and_true(Bool.not(String.is_empty(nv)), String.eq(nv, nv),
    Equal.cong(Bool, Bool, x => Bool.not(x), String.is_empty(nv), False{}, named), Eq.string_eq_self(nv))

# the directory of a ledger that was found, "" for none
def dir.of(found: Maybe<&2, WWorkspace.Ledger>) -> String:
  match found:
    case None{}:
      ""
    case Some{ledger}:
      WWorkspace.segs.text(WWorkspace.ledger.dir(ledger))

# LAW: the directory a listed ez.toml is read in is its ledger's
law dir_is_ledger:
  for at: Maybe<&2, List<&2, String>>
  for +nn: String
  for +ww: Bool
  {J.found.dir(at) == dir.of(WWorkspace.ledger.go(at, nn, ww)) : String}

def dir_is_ledger(at, _nn, _ww):
  match at:
    case None{}:
      {==}
    case Some{[]}:
      {==}
    case Some{_hd <> _tl}:
      {==}

def Laws.listed_with_root_lock(path, text, _toml, lock, ledger, own):
  +at = WWorkspace.cut(WWorkspace.segs.of(path), "ez.toml")
  +ss = T.sects(T.parse(text))
  Equal.cong(String, J.Found, dir => J.Found{path, Book.Book{text, dir, Book.pins.read(lock)}}, J.found.dir(at),
    WWorkspace.segs.text(WWorkspace.ledger.dir(ledger)),
    Equal.trans(String, J.found.dir(at), dir.of(WWorkspace.ledger.of(path, text)),
      WWorkspace.segs.text(WWorkspace.ledger.dir(ledger)),
      dir_is_ledger(at, T.value(WWorkspace.pairs.of(ss, "package"), "name"), WWorkspace.sect.has(ss, "workspace")),
      Equal.cong(Maybe<&2, WWorkspace.Ledger>, String, x => dir.of(x), WWorkspace.ledger.of(path, text), Some{ledger},
        own)))

def Laws.member_reads_the_same(_text, _lock, _root, _dir):
  {==}
