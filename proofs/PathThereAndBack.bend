# proofs of laws/PathThereAndBack.bend
import Base
import ../src/check/eq.bend as Eq
import ../src/check/str.bend as S
import ./lemmas/PathWalk.bend as L
import ../src/pkg/path.bend as P
import ../laws/PathThereAndBack.bend as Laws
import ../laws/defs/PlainNames.bend as D

# LAW: a directory of names does not begin at the root, whatever follows it
law dir_relative:
  for dir: String
  for +x: String
  for +names: {D.plain(dir) == True{} : Bool}
  {String.starts_with(String.append(dir, x), "/") == False{} : Bool}

# once it is known whether its first character is a separator
law dir_relative.arm:
  for +h: Char
  for +t: String
  for +x: String
  for b: Bool
  for +eb: {Char.is_eq(h, '/') == b : Bool}
  for +names: {D.names(String.split.fin(h, String.split(t, '/'), b)) == True{} : Bool}
  {String.starts_with(SCon{h, String.append(t, x)}, "/") == False{} : Bool}

def dir_relative.arm(h, t, x, b, eb, names):
  match b:
    case True{}:
      Eq.bit.absurd(&2, {String.starts_with(SCon{h, String.append(t, x)}, "/") == False{} : Bool}, names)
    case False{}:
      L.not_root(h, String.append(t, x), eb)

def dir_relative(dir, x, names):
  match dir:
    case SNil{}:
      Eq.bit.absurd(&2, {String.starts_with(String.append(SNil{}, x), "/") == False{} : Bool}, names)
    case SCon{+h, +t}:
      dir_relative.arm(h, t, x, Char.is_eq(h, '/'), {==}, names)

# LAW: a directory of names is not empty
law dir_full:
  for dir: String
  for +names: {D.plain(dir) == True{} : Bool}
  {String.is_empty(dir) == False{} : Bool}

def dir_full(dir, names):
  match dir:
    case SNil{}:
      Eq.bit.absurd(&2, {String.is_empty(SNil{}) == False{} : Bool}, names)
    case SCon{_h, _t}:
      {==}

# LAW: a URL or a path that is kept as it is wherever it is read from is none
# of the three
law relative.anchor:
  for +path: String
  for +e: {P.fixed(path) == False{} : Bool}
  for +here: String
  {P.anchor(here, path) == P.join(here, path) : String}

def relative.anchor(path, e, here):
  +tail = L.or_right(String.contains(path, "://"),
    Bool.or(String.starts_with(path, "/"), String.starts_with(path, "git@")), e)
  %Equal.sym(Bool, String.contains(path, "://"), False{},
      L.or_left(String.contains(path, "://"),
        Bool.or(String.starts_with(path, "/"), String.starts_with(path, "git@")), e))
    : {P.anchor.at(_, here, path) == P.join(here, path) : String}
  %Equal.sym(Bool, Bool.or(String.starts_with(path, "/"), String.starts_with(path, "git@")), False{}, tail)
    : {P.anchor.path(_, here, path) == P.join(here, path) : String}
  {==}

# LAW: a join of solid components, split and walked, is them walked
law joined:
  for way: List<&2, String>
  for +st: P.Walk
  for +e: {L.solids(way) == True{} : Bool}
  {P.norm.walk(String.split(String.join(way, "/"), '/'), st) == P.norm.walk(way, st) : P.Walk}

def joined(way, st, e):
  match way:
    case []:
      L.skip(st)
    case +x <> +r:
      Equal.cong(List<&2, String>, P.Walk, z => P.norm.walk(z, st),
        String.split(String.join.go(r, x, "/"), '/'), x <> r, L.split_join(r, x, e))

# a walk that has walked nothing
def init() -> P.Walk:
  P.Walk{False{}, []}

# LAW: the way back from a directory of names, read from it, is the normal form
# of the path walked
law read_back:
  for +dir: String
  for +url: String
  for +names: {D.plain(dir) == True{} : Bool}
  for +rel: {String.starts_with(url, "/") == False{} : Bool}
  {P.norm(String.append(dir, SCon{'/', P.norm(String.join(P.back.go(String.split(dir, '/'),
      String.split(P.norm(url), '/')), "/"))})) == P.norm(url) : String}

def read_back(dir, url, names, rel):
  +here = String.split(dir, '/')
  +path = String.split(P.norm(url), '/')
  +way = P.back.go(here, path)
  +body = String.join(way, "/")
  +start = init()
  +whole = String.append(dir, SCon{'/', P.norm(body)})
  +solid = Equal.trans(Bool,
    L.solids(path),
    L.solids(String.split(P.norm.rel(String.join(L.parts(url), "/")), '/')),
    True{},
    Equal.cong(String, Bool, x => L.solids(String.split(x, '/')),
      P.norm(url), P.norm.rel(String.join(L.parts(url), "/")), L.norm_parts(url, rel)),
    L.rel_solid(L.parts(url), L.parts_solid(url)))
  +ways = L.go_solid(here, path, solid)
  +walked = Equal.trans(P.Walk,
    P.norm.walk(String.split(whole, '/'), start),
    P.norm.walk(List.append(&2, String, here, String.split(P.norm(body), '/')), start),
    P.norm.walk(String.split(url, '/'), start),
    Equal.cong(List<&2, String>, P.Walk, x => P.norm.walk(x, start),
      String.split(whole, '/'), List.append(&2, String, here, String.split(P.norm(body), '/')),
      L.split_append(dir, P.norm(body))),
    Equal.trans(P.Walk,
      P.norm.walk(List.append(&2, String, here, String.split(P.norm(body), '/')), start),
      P.norm.walk(String.split(P.norm(body), '/'), P.norm.walk(here, start)),
      P.norm.walk(String.split(url, '/'), start),
      L.walk_append(here, String.split(P.norm(body), '/'), start),
      Equal.trans(P.Walk,
        P.norm.walk(String.split(P.norm(body), '/'), P.norm.walk(here, start)),
        P.norm.walk(String.split(body, '/'), P.norm.walk(here, start)),
        P.norm.walk(String.split(url, '/'), start),
        L.norm_walk(body, P.norm.walk(here, start), L.join_relative(way, ways)),
        Equal.trans(P.Walk,
          P.norm.walk(String.split(body, '/'), P.norm.walk(here, start)),
          P.norm.walk(way, P.norm.walk(here, start)),
          P.norm.walk(String.split(url, '/'), start),
          joined(way, P.norm.walk(here, start), ways),
          Equal.trans(P.Walk,
            P.norm.walk(way, P.norm.walk(here, start)),
            P.norm.walk(path, start),
            P.norm.walk(String.split(url, '/'), start),
            L.go_walk(here, path, start, names),
            L.norm_walk(url, start, rel))))))
  %Equal.sym(Bool, String.starts_with(whole, "/"), False{}, dir_relative(dir, SCon{'/', P.norm(body)}, names))
    : {P.norm.fin(P.norm.walk(String.split(whole, '/'), P.Walk{_, []})) == P.norm(url) : String}
  %Equal.sym(P.Walk, P.norm.walk(String.split(whole, '/'), start), P.norm.walk(String.split(url, '/'), start),
      walked)
    : {P.norm.fin(_) == P.norm(url) : String}
  %Equal.sym(Bool, String.starts_with(url, "/"), False{}, rel)
    : {P.norm.fin(P.norm.walk(String.split(url, '/'), start))
      == P.norm.fin(P.norm.walk(String.split(url, '/'), P.Walk{_, []})) : String}
  {==}

def Laws.there_and_back(dir, url, names, rel, kept, way):
  +start = L.or_left(String.starts_with(url, "/"), String.starts_with(url, "git@"),
    L.or_right(String.contains(url, "://"),
      Bool.or(String.starts_with(url, "/"), String.starts_with(url, "git@")), rel))
  +root = Equal.trans(String, P.anchor("", url), P.join("", url), P.norm(url),
    relative.anchor(url, rel, ""), {==})
  +full = dir_full(dir, names)
  +back = P.norm(String.join(P.back.go(String.split(dir, '/'), String.split(P.norm(url), '/')), "/"))
  +fixed = Equal.trans(Bool, P.fixed(P.norm(url)), P.fixed(P.anchor("", url)), False{},
    Equal.cong(String, Bool, x => P.fixed(x), P.norm(url), P.anchor("", url),
      Equal.sym(String, P.anchor("", url), P.norm(url), root)),
    kept)
  +there = Equal.trans(String, P.back(dir, P.anchor("", url)), P.back(dir, P.norm(url)), back,
    Equal.cong(String, String, x => P.back(dir, x), P.anchor("", url), P.norm(url), root),
    Equal.cong(Bool, String, x => P.back.path(x, dir, P.norm(url)),
      Bool.or(P.fixed(P.norm(url)), String.is_empty(dir)), False{},
      Equal.trans(Bool, Bool.or(P.fixed(P.norm(url)), String.is_empty(dir)), Bool.or(False{}, String.is_empty(dir)),
        False{},
        Equal.cong(Bool, Bool, x => Bool.or(x, String.is_empty(dir)), P.fixed(P.norm(url)), False{}, fixed),
        full)))
  +clear = Equal.trans(Bool, P.fixed(back), P.fixed(P.back(dir, P.anchor("", url))), False{},
    Equal.cong(String, Bool, x => P.fixed(x), back, P.back(dir, P.anchor("", url)),
      Equal.sym(String, P.back(dir, P.anchor("", url)), back, there)),
    way)
  %Equal.sym(String, P.back(dir, P.anchor("", url)), back, there)
    : {P.anchor(dir, _) == P.anchor("", url) : String}
  %Equal.sym(String, P.anchor("", url), P.norm(url), root)
    : {P.anchor(dir, back) == _ : String}
  %Equal.sym(String, P.anchor(dir, back), P.join(dir, back), relative.anchor(back, clear, dir))
    : {_ == P.norm(url) : String}
  %Equal.sym(Bool, String.is_empty(dir), False{}, full)
    : {P.norm(P.join.at(_, dir, back)) == P.norm(url) : String}
  read_back(dir, url, names, start)
