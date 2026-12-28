# proofs of laws/WorkspaceAddMovesMembers.bend
import Base
import ../src/check/eq.bend as Eq
import ../src/check/str.bend as Str
import ../src/ez/named.bend as Named
import ../src/pkg/path.bend as Path
import ../src/ledger/manifest.bend as M
import ../src/ledger/render.bend as Rend
import ../src/ledger/upgrade.bend as U
import ../src/lock/plan.bend as P
import ../src/lock/book.bend as Book
import ../src/lock/asks.bend as Asks
import ../src/add/moves.bend as Mvs
import ../src/ws/workspace.bend as WWorkspace
import ../src/ws/joint.bend as J
import ../src/ws/up.bend as UUp
import ../src/ws/spread.bend as Sp
import ../laws/WorkspaceAddMovesMembers.bend as Laws
import ./lemmas/AsksReadBack.bend as M9

# ---------------------------------------------------------------------------
# one entry

# LAW: an `or` with a half that answered True is True
law or_true:
  for a: Bool
  {Bool.or(a, True{}) == True{} : Bool}

def or_true(a):
  match a:
    case True{}:
      {==}
    case False{}:
      {==}

# LAW: a pin that is held is held behind any other
law pin_put_holds:
  for hit: Bool
  for +at: String
  for +rest: List<&2, String>
  for +own: String
  for +yes: {Sp.held(rest, own) == True{} : Bool}
  {Sp.held(Sp.pins.put(hit, at, rest), own) == True{} : Bool}

def pin_put_holds(hit, at, rest, own, yes):
  match hit:
    case True{}:
      %Equal.sym(Bool, Sp.held(rest, own), True{}, yes) : {Bool.or(String.eq(at, own), _) == True{} : Bool}
      or_true(String.eq(at, own))
    case False{}:
      yes

# LAW: what an entry of a key the add replaces is pinned at is held, wherever
# the entry is
law pins_hold:
  for pre: List<&2, M.Dep>
  for +every: Bool
  for +key: String
  for +own: M.Dep
  for +tl: List<&2, M.Dep>
  for +hit: {Bool.or(every, String.eq(M.dep.name(own), key)) == True{} : Bool}
  {Sp.held(Sp.pins(every, key, List.append(&2, M.Dep, pre, own <> tl)), Sp.pin(M.source.dep(own))) == True{} : Bool}

def pins_hold(pre, every, key, own, tl, hit):
  match pre:
    case []:
      %Equal.sym(Bool, Bool.or(every, String.eq(M.dep.name(own), key)), True{}, hit)
        : {Sp.held(Sp.pins.put(_, Sp.pin(M.source.dep(own)), Sp.pins(every, key, tl)), Sp.pin(M.source.dep(own)))
          == True{} : Bool}
      %Equal.sym(Bool, String.eq(Sp.pin(M.source.dep(own)), Sp.pin(M.source.dep(own))), True{},
        Eq.string_eq_self(Sp.pin(M.source.dep(own))))
        : {Bool.or(_, Sp.held(Sp.pins(every, key, tl), Sp.pin(M.source.dep(own)))) == True{} : Bool}
      {==}
    case +hd <> +mt:
      pin_put_holds(Bool.or(every, String.eq(M.dep.name(hd), key)), Sp.pin(M.source.dep(hd)),
        Sp.pins(every, key, List.append(&2, M.Dep, mt, own <> tl)), Sp.pin(M.source.dep(own)),
        pins_hold(mt, every, key, own, tl, hit))

# LAW: an entry of another key adds nothing, when the add replaces one key's
law pins_skip:
  for +every: Bool
  for +key: String
  for +own: M.Dep
  for +tl: List<&2, M.Dep>
  for one: {every == False{} : Bool}
  for ne: {String.eq(M.dep.name(own), key) == False{} : Bool}
  {Sp.pins(every, key, own <> tl) == Sp.pins(every, key, tl) : List<&2, String>}

def pins_skip(every, key, own, tl, one, ne):
  %Equal.sym(Bool, String.eq(M.dep.name(own), key), False{}, ne)
    : {Sp.pins.put(Bool.or(every, _), Sp.pin(M.source.dep(own)), Sp.pins(every, key, tl)) == Sp.pins(every, key, tl)
      : List<&2, String>}
  %Equal.sym(Bool, every, False{}, one)
    : {Sp.pins.put(Bool.or(_, False{}), Sp.pin(M.source.dep(own)), Sp.pins(every, key, tl)) == Sp.pins(every, key, tl)
      : List<&2, String>}
  {==}

def Laws.plain_replaces_every_version(key, pre, own, tl):
  pins_hold(pre, True{}, key, own, tl, {==})

def Laws.every_add_replaces_its_key(rename, several, pre, own, tl):
  +every = Bool.and(String.is_empty(rename), Bool.not(several))
  pins_hold(pre, every, M.dep.name(own), own, tl,
    Equal.trans(Bool, Bool.or(every, String.eq(M.dep.name(own), M.dep.name(own))), Bool.or(every, True{}), True{},
      Equal.cong(Bool, Bool, b => Bool.or(every, b), String.eq(M.dep.name(own), M.dep.name(own)), True{},
        Eq.string_eq_self(M.dep.name(own))), or_true(every)))

def Laws.rename_replaces_no_other(rename, key, several, own, tl, given, ne):
  pins_skip(Bool.and(String.is_empty(rename), Bool.not(several)), key, own, tl,
    Equal.cong(Bool, Bool, b => Bool.and(b, Bool.not(several)), String.is_empty(rename), False{}, given), ne)

def Laws.several_replace_no_other(rename, key, own, tl, ne):
  pins_skip(Bool.and(String.is_empty(rename), False{}), key, own, tl, Str.and_false(String.is_empty(rename)), ne)

# LAW: a version another than this one is found whatever comes before it
law differs_after:
  for mid: List<&2, M.Dep>
  for +part: String
  for +kb: String
  for +hb: String
  for +eb: String
  for +vb: String
  for +tl: List<&2, M.Dep>
  for +va: String
  for +pb: {Sp.part.eq(Named.hub.part(vb), part) == True{} : Bool}
  for +ne: {String.eq(vb, va) == False{} : Bool}
  {Sp.differs(Sp.versions(List.append(&2, M.Dep, mid, M.Dep{kb, hb, eb, M.Hub{vb}} <> tl), part), va) == True{} : Bool}

# LAW: and whatever an entry before it adds
law differs_behind:
  for src: M.Source
  for +part: String
  for +rest: List<&2, String>
  for +va: String
  for +yes: {Sp.differs(rest, va) == True{} : Bool}
  {Sp.differs(List.append(&2, String, Sp.version(src, part), rest), va) == True{} : Bool}

# LAW: whether or not it is a version of the package
law differs_put:
  for hit: Bool
  for +nv: String
  for +rest: List<&2, String>
  for +va: String
  for +yes: {Sp.differs(rest, va) == True{} : Bool}
  {Sp.differs(List.append(&2, String, Bool.pick(List<&2, String>, hit, [nv], []), rest), va) == True{} : Bool}

def differs_put(hit, nv, rest, va, yes):
  match hit:
    case True{}:
      %Equal.sym(Bool, Sp.differs(rest, va), True{}, yes)
        : {Bool.or(Bool.not(String.eq(nv, va)), _) == True{} : Bool}
      or_true(Bool.not(String.eq(nv, va)))
    case False{}:
      yes

def differs_behind(src, part, rest, va, yes):
  match src:
    case M.Hub{+nv}:
      differs_put(Sp.part.eq(Named.hub.part(nv), part), nv, rest, va, yes)
    case M.Git{_u, _r, _t, _o, _n, _v}:
      yes
    case M.Member{_p, _n}:
      yes

def differs_after(mid, part, kb, hb, eb, vb, tl, va, pb, ne):
  match mid:
    case []:
      %Equal.sym(Bool, Sp.part.eq(Named.hub.part(vb), part), True{}, pb)
        : {Sp.differs(List.append(&2, String, Bool.pick(List<&2, String>, _, [vb], []), Sp.versions(tl, part)), va)
          == True{} : Bool}
      %Equal.sym(Bool, String.eq(vb, va), False{}, ne)
        : {Bool.or(Bool.not(_), Sp.differs(Sp.versions(tl, part), va)) == True{} : Bool}
      {==}
    case hd <> +mt:
      match hd:
        case M.Dep{_k, _h, _e, src}:
          differs_behind(src, part, Sp.versions(List.append(&2, M.Dep, mt, M.Dep{kb, hb, eb, M.Hub{vb}} <> tl), part),
            va, differs_after(mt, part, kb, hb, eb, vb, tl, va, pb, ne))

def Laws.two_versions_are_several(nv, _ka, _ha, _ea, va, mid, kb, hb, eb, vb, tl, pa, pb, ne):
  %Equal.sym(Bool, Sp.part.eq(Named.hub.part(va), Named.hub.part(nv)), True{}, pa)
    : {Sp.apart(List.append(&2, String, Bool.pick(List<&2, String>, _, [va], []),
        Sp.versions(List.append(&2, M.Dep, mid, M.Dep{kb, hb, eb, M.Hub{vb}} <> tl), Named.hub.part(nv)))) == True{}
      : Bool}
  differs_after(mid, Named.hub.part(nv), kb, hb, eb, vb, tl, va, pb, ne)

def Laws.repin_other_pin(dir, olds, own, dep, other):
  %Equal.sym(Bool, Sp.held(olds, Sp.pin(M.source.dep(own))), False{}, other)
    : {Sp.repin.at(_, dir, own, dep) == own : M.Dep}
  {==}

# LAW: a hub entry's source, once it is known whether it takes the add's, is
# told by the two sources alone
law put_source:
  for hit: Bool
  for +ka: String
  for +ha: String
  for +ea: String
  for +kb: String
  for +hb: String
  for +eb: String
  for +nv: String
  for +nn: String
  for dep: M.Dep
  {M.source.dep(Sp.repin.put(hit, M.Dep{ka, ha, ea, M.Hub{nv}}, M.Hub{nn}, dep))
    == M.source.dep(Sp.repin.put(hit, M.Dep{kb, hb, eb, M.Hub{nv}}, M.Hub{nn}, dep)) : M.Source}

def put_source(hit, _ka, _ha, _ea, _kb, _hb, _eb, _nv, _nn, dep):
  match hit:
    case True{}:
      match dep:
        case M.Dep{_n, _h, _e, _s}:
          {==}
    case False{}:
      {==}

# LAW: whatever the source the add records
law hub_source:
  for src: M.Source
  for +ka: String
  for +ha: String
  for +ea: String
  for +kb: String
  for +hb: String
  for +eb: String
  for +nv: String
  for +dep: M.Dep
  {M.source.dep(Sp.repin.hub(src, nv, M.Dep{ka, ha, ea, M.Hub{nv}}, dep))
    == M.source.dep(Sp.repin.hub(src, nv, M.Dep{kb, hb, eb, M.Hub{nv}}, dep)) : M.Source}

def hub_source(src, ka, ha, ea, kb, hb, eb, nv, dep):
  match src:
    case M.Hub{+nn}:
      put_source(Sp.part.eq(Named.hub.part(nv), Named.hub.part(nn)), ka, ha, ea, kb, hb, eb, nv, nn, dep)
    case M.Git{_u, _r, _t, _o, _n, _v}:
      {==}
    case M.Member{_p, _n}:
      {==}

# LAW: and whether or not the add replaces that version
law at_source:
  for hit: Bool
  for +da: String
  for +ka: String
  for +ha: String
  for +ea: String
  for +db: String
  for +kb: String
  for +hb: String
  for +eb: String
  for +nv: String
  for +dep: M.Dep
  {M.source.dep(Sp.repin.at(hit, da, M.Dep{ka, ha, ea, M.Hub{nv}}, dep))
    == M.source.dep(Sp.repin.at(hit, db, M.Dep{kb, hb, eb, M.Hub{nv}}, dep)) : M.Source}

def at_source(hit, _da, ka, ha, ea, _db, kb, hb, eb, nv, dep):
  match hit:
    case True{}:
      hub_source(M.source.dep(dep), ka, ha, ea, kb, hb, eb, nv, dep)
    case False{}:
      {==}

def Laws.one_version_stays_one(mv, nv, da, ka, ha, ea, db, kb, hb, eb):
  match mv:
    case Sp.Moving{+olds, +dep}:
      at_source(Sp.held(olds, nv), da, ka, ha, ea, db, kb, hb, eb, nv, dep)

def Laws.repin_hub(dir, olds, key, oh, oe, on, name, nh, ne, nn, pick, full, part):
  %Equal.sym(Bool, Sp.held(olds, on), True{}, pick)
    : {Sp.repin.at(_, dir, M.Dep{key, oh, oe, M.Hub{on}}, M.Dep{name, nh, ne, M.Hub{nn}})
      == M.Dep{key, nh, ne, M.Hub{nn}} : M.Dep}
  %Equal.sym(Bool, String.is_empty(Named.hub.part(nn)), False{}, full)
    : {Sp.repin.put(Bool.and(Bool.not(_), String.eq(Named.hub.part(on), Named.hub.part(nn))),
        M.Dep{key, oh, oe, M.Hub{on}}, M.Hub{nn}, M.Dep{name, nh, ne, M.Hub{nn}}) == M.Dep{key, nh, ne, M.Hub{nn}}
      : M.Dep}
  %Equal.sym(Bool, String.eq(Named.hub.part(on), Named.hub.part(nn)), True{}, part)
    : {Sp.repin.put(_, M.Dep{key, oh, oe, M.Hub{on}}, M.Hub{nn}, M.Dep{name, nh, ne, M.Hub{nn}})
      == M.Dep{key, nh, ne, M.Hub{nn}} : M.Dep}
  {==}

# LAW: an entry its source keeps as it was is so whatever the add replaces
law at_keeps:
  for hit: Bool
  for +dir: String
  for +own: M.Dep
  for +dep: M.Dep
  for kept: {Sp.repin.src(M.source.dep(own), dir, own, dep) == own : M.Dep}
  {Sp.repin.at(hit, dir, own, dep) == own : M.Dep}

def at_keeps(hit, _dir, _own, _dep, kept):
  match hit:
    case True{}:
      kept
    case False{}:
      {==}

# LAW: a hub package of another name part keeps its entry as it was
law src_other_hub:
  for +dir: String
  for +key: String
  for +oh: String
  for +oe: String
  for +on: String
  for name: String
  for +nh: String
  for +ne: String
  for +nn: String
  for part: {String.eq(Named.hub.part(on), Named.hub.part(nn)) == False{} : Bool}
  {Sp.repin.src(M.Hub{on}, dir, M.Dep{key, oh, oe, M.Hub{on}}, M.Dep{name, nh, ne, M.Hub{nn}})
    == M.Dep{key, oh, oe, M.Hub{on}} : M.Dep}

def src_other_hub(_dir, key, oh, oe, on, name, nh, ne, nn, part):
  %Equal.sym(Bool, Sp.part.eq(Named.hub.part(on), Named.hub.part(nn)), False{},
    Equal.trans(Bool, Sp.part.eq(Named.hub.part(on), Named.hub.part(nn)),
      Bool.and(Bool.not(String.is_empty(Named.hub.part(nn))), False{}), False{},
      Equal.cong(Bool, Bool, b => Bool.and(Bool.not(String.is_empty(Named.hub.part(nn))), b),
        String.eq(Named.hub.part(on), Named.hub.part(nn)), False{}, part),
      Str.and_false(Bool.not(String.is_empty(Named.hub.part(nn))))))
    : {Sp.repin.put(_, M.Dep{key, oh, oe, M.Hub{on}}, M.Hub{nn}, M.Dep{name, nh, ne, M.Hub{nn}})
      == M.Dep{key, oh, oe, M.Hub{on}} : M.Dep}
  {==}

def Laws.repin_other_hub(dir, olds, key, oh, oe, on, name, nh, ne, nn, part):
  at_keeps(Sp.held(olds, on), dir, M.Dep{key, oh, oe, M.Hub{on}}, M.Dep{name, nh, ne, M.Hub{nn}},
    src_other_hub(dir, key, oh, oe, on, name, nh, ne, nn, part))

def Laws.repin_git(
  dir,
  olds,
  key,
  oh,
  entry,
  url,
  rev,
  tag,
  root,
  nar,
  vend,
  name,
  nh,
  nu,
  nrev,
  ntag,
  nroot,
  nnar,
  nvend,
  pick,
  same
):
  %Equal.sym(Bool, Sp.held(olds, rev), True{}, pick)
    : {Sp.repin.at(_, dir, M.Dep{key, oh, entry, M.Git{url, rev, tag, root, nar, vend}},
        M.Dep{name, nh, entry, M.Git{nu, nrev, ntag, nroot, nnar, nvend}})
      == M.Dep{key, nh, entry, M.Git{url, nrev, ntag, nroot, nnar, vend}} : M.Dep}
  %Equal.sym(Bool, String.eq(Path.anchor(dir, url), nu), True{}, same)
    : {Sp.repin.put(Bool.and(_, String.eq(entry, entry)), M.Dep{key, oh, entry, M.Git{url, rev, tag, root, nar, vend}},
        M.Git{url, nrev, ntag, nroot, nnar, vend}, M.Dep{name, nh, entry, M.Git{nu, nrev, ntag, nroot, nnar, nvend}})
      == M.Dep{key, nh, entry, M.Git{url, nrev, ntag, nroot, nnar, vend}} : M.Dep}
  %Equal.sym(Bool, String.eq(entry, entry), True{}, Eq.string_eq_self(entry))
    : {Sp.repin.put(_, M.Dep{key, oh, entry, M.Git{url, rev, tag, root, nar, vend}},
        M.Git{url, nrev, ntag, nroot, nnar, vend}, M.Dep{name, nh, entry, M.Git{nu, nrev, ntag, nroot, nnar, nvend}})
      == M.Dep{key, nh, entry, M.Git{url, nrev, ntag, nroot, nnar, vend}} : M.Dep}
  {==}

# LAW: and so does a git source of another url
law src_other_git:
  for +dir: String
  for +key: String
  for +oh: String
  for +oe: String
  for +url: String
  for +rev: String
  for +tag: String
  for +root: String
  for +nar: String
  for +vend: Bool
  for name: String
  for +nh: String
  for +ne: String
  for +nu: String
  for +nrev: String
  for +ntag: String
  for +nroot: String
  for +nnar: String
  for +nvend: Bool
  for other: {String.eq(Path.anchor(dir, url), nu) == False{} : Bool}
  {Sp.repin.src(M.Git{url, rev, tag, root, nar, vend}, dir, M.Dep{key, oh, oe, M.Git{url, rev, tag, root, nar, vend}},
    M.Dep{name, nh, ne, M.Git{nu, nrev, ntag, nroot, nnar, nvend}})
    == M.Dep{key, oh, oe, M.Git{url, rev, tag, root, nar, vend}} : M.Dep}

def src_other_git(
  dir,
  key,
  oh,
  oe,
  url,
  rev,
  tag,
  root,
  nar,
  vend,
  name,
  nh,
  ne,
  nu,
  nrev,
  ntag,
  nroot,
  nnar,
  nvend,
  other
):
  %Equal.sym(Bool, String.eq(Path.anchor(dir, url), nu), False{}, other)
    : {Sp.repin.put(Bool.and(_, String.eq(oe, ne)), M.Dep{key, oh, oe, M.Git{url, rev, tag, root, nar, vend}},
        M.Git{url, nrev, ntag, nroot, nnar, vend}, M.Dep{name, nh, ne, M.Git{nu, nrev, ntag, nroot, nnar, nvend}})
      == M.Dep{key, oh, oe, M.Git{url, rev, tag, root, nar, vend}} : M.Dep}
  {==}

def Laws.repin_other_git(
  dir,
  olds,
  key,
  oh,
  oe,
  url,
  rev,
  tag,
  root,
  nar,
  vend,
  name,
  nh,
  ne,
  nu,
  nrev,
  ntag,
  nroot,
  nnar,
  nvend,
  other
):
  at_keeps(Sp.held(olds, rev), dir, M.Dep{key, oh, oe, M.Git{url, rev, tag, root, nar, vend}},
    M.Dep{name, nh, ne, M.Git{nu, nrev, ntag, nroot, nnar, nvend}},
    src_other_git(dir, key, oh, oe, url, rev, tag, root, nar, vend, name, nh, ne, nu, nrev, ntag, nroot,
      nnar, nvend, other))

# LAW: an entry for a workspace member is not moved
law repin_member:
  for +dir: String
  for +key: String
  for +oh: String
  for +oe: String
  for +path: String
  for +named: String
  for +mv: Sp.Moving
  {Sp.repin(dir, M.Dep{key, oh, oe, M.Member{path, named}}, mv) == M.Dep{key, oh, oe, M.Member{path, named}} : M.Dep}

def repin_member(dir, key, oh, oe, path, named, mv):
  match mv:
    case Sp.Moving{+olds, +dep}:
      at_keeps(Sp.held(olds, ""), dir, M.Dep{key, oh, oe, M.Member{path, named}}, dep, {==})

# LAW: an entry keeps its key whether or not it takes what the add records
law put_key:
  for hit: Bool
  for +own: M.Dep
  for src: M.Source
  for dep: M.Dep
  {M.dep.name(Sp.repin.put(hit, own, src, dep)) == M.dep.name(own) : String}

def put_key(hit, own, _src, dep):
  match hit:
    case False{}:
      {==}
    case True{}:
      match own:
        case M.Dep{_k, _h, _e, _s}:
          match dep:
            case M.Dep{_n, _nh, _ne, _ns}:
              {==}

# LAW: a hub package's entry keeps its key
law hub_key:
  for src: M.Source
  for +named: String
  for +own: M.Dep
  for +dep: M.Dep
  {M.dep.name(Sp.repin.hub(src, named, own, dep)) == M.dep.name(own) : String}

def hub_key(src, named, own, dep):
  match src:
    case M.Hub{+nv}:
      put_key(Sp.part.eq(Named.hub.part(named), Named.hub.part(nv)), own, M.Hub{nv}, dep)
    case M.Git{_u, _r, _t, _o, _n, _v}:
      {==}
    case M.Member{_p, _n}:
      {==}

# LAW: and so does a git source's
law git_key:
  for src: M.Source
  for +at: String
  for +own: M.Dep
  for +dep: M.Dep
  {M.dep.name(Sp.repin.git(src, at, own, dep)) == M.dep.name(own) : String}

def git_key(src, at, own, dep):
  match src:
    case M.Hub{_nv}:
      {==}
    case M.Git{+u, +r, +t, +o, +n, +v}:
      put_key(Bool.and(String.eq(at, u), String.eq(M.dep.entry(own), M.dep.entry(dep))), own,
        UUp.source.back(M.source.dep(own), M.Git{u, r, t, o, n, v}), dep)
    case M.Member{_p, _n}:
      {==}

# LAW: whatever the entry's source is
law src_key:
  for src: M.Source
  for +dir: String
  for +own: M.Dep
  for +dep: M.Dep
  {M.dep.name(Sp.repin.src(src, dir, own, dep)) == M.dep.name(own) : String}

def src_key(src, dir, own, dep):
  match src:
    case M.Hub{+nv}:
      hub_key(M.source.dep(dep), nv, own, dep)
    case M.Git{+u, _r, _t, _o, _n, _v}:
      git_key(M.source.dep(dep), Path.anchor(dir, u), own, dep)
    case M.Member{_p, _n}:
      {==}

# LAW: whether or not the add replaces its pin
law at_key:
  for hit: Bool
  for +dir: String
  for +own: M.Dep
  for +dep: M.Dep
  {M.dep.name(Sp.repin.at(hit, dir, own, dep)) == M.dep.name(own) : String}

def at_key(hit, dir, own, dep):
  match hit:
    case True{}:
      src_key(M.source.dep(own), dir, own, dep)
    case False{}:
      {==}

# LAW: an entry moved, or not, keeps its key
law repin_keeps_key:
  for +dir: String
  for +own: M.Dep
  for +mv: Sp.Moving
  {M.dep.name(Sp.repin(dir, own, mv)) == M.dep.name(own) : String}

def repin_keeps_key(dir, own, mv):
  match mv:
    case Sp.Moving{+olds, +dep}:
      at_key(Sp.held(olds, Sp.pin(M.source.dep(own))), dir, own, dep)

# ---------------------------------------------------------------------------
# one entry of a package the add replaces with another

def Laws.gone_needs_rename(_was, _dep):
  {==}

def Laws.gone_is_what_the_key_had(rename, was, dep, given, another):
  +none : M.Dep = M.Dep{"", "", "", M.Hub{""}}
  %Equal.sym(Bool, String.is_empty(rename), False{}, given)
    : {Bool.pick(M.Dep, Bool.and(Bool.not(_), Sp.other(was, dep)), was, none) == was : M.Dep}
  %Equal.sym(Bool, Sp.other(was, dep), True{}, another) : {Bool.pick(M.Dep, _, was, none) == was : M.Dep}
  {==}

def Laws.gone_same_package(rename, was, dep, same):
  +none : M.Dep = M.Dep{"", "", "", M.Hub{""}}
  %Equal.sym(Bool, Sp.other(was, dep), False{}, same)
    : {Bool.pick(M.Dep, Bool.and(Bool.not(String.is_empty(rename)), _), was, none) == none : M.Dep}
  %Equal.sym(Bool, Bool.and(Bool.not(String.is_empty(rename)), False{}), False{},
    Str.and_false(Bool.not(String.is_empty(rename)))) : {Bool.pick(M.Dep, _, was, none) == none : M.Dep}
  {==}

def Laws.hub_and_git_are_two(key, hash, entry, nv, dep, git):
  match dep:
    case M.Dep{+dn, +dh, +de, ds}:
      match ds:
        case M.Hub{+on}:
          Eq.bit.absurd(&2, {Sp.other(M.Dep{key, hash, entry, M.Hub{nv}}, M.Dep{dn, dh, de, M.Hub{on}}) == True{}
            : Bool}, git)
        case M.Git{_u, _r, _t, _o, _n, _v}:
          {==}
        case M.Member{_p, _n}:
          {==}

def Laws.replaced_in_every_ledger(dir, own, gone, olds, dep, member, full, hash, open, reads):
  match dep:
    case M.Dep{+dn, +dh, +de, +ds}:
      +dep : M.Dep = M.Dep{dn, dh, de, ds}
      +mv : Sp.Moving = Sp.Moving{olds, dep}
      +new : M.Dep = M.Dep{M.dep.name(own), dh, de,
        Rend.revend(M.source.vendor(M.source.dep(own)), Sp.source.from(dir, ds))}
      %Equal.sym(Bool, Named.member.src(M.source.dep(own)), False{}, member)
        : {Sp.change.at(Bool.and(Bool.not(_), Bool.and(Bool.and(Bool.not(String.is_empty(M.dep.hash(gone))),
            String.eq(M.dep.hash(own), M.dep.hash(gone))), Bool.and(Bool.not(Sp.settled(dir, own, dep)),
              Sp.reads(dir, ds)))), dir, own, mv, dep) == new : M.Dep}
      %Equal.sym(Bool, String.is_empty(M.dep.hash(gone)), False{}, full)
        : {Sp.change.at(Bool.and(Bool.and(Bool.not(_), String.eq(M.dep.hash(own), M.dep.hash(gone))),
            Bool.and(Bool.not(Sp.settled(dir, own, dep)), Sp.reads(dir, ds))), dir, own, mv, dep) == new : M.Dep}
      %Equal.sym(Bool, String.eq(M.dep.hash(own), M.dep.hash(gone)), True{}, hash)
        : {Sp.change.at(Bool.and(_, Bool.and(Bool.not(Sp.settled(dir, own, dep)), Sp.reads(dir, ds))),
            dir, own, mv, dep) == new : M.Dep}
      %Equal.sym(Bool, Sp.settled(dir, own, dep), False{}, open)
        : {Sp.change.at(Bool.and(Bool.not(_), Sp.reads(dir, ds)), dir, own, mv, dep) == new : M.Dep}
      %Equal.sym(Bool, Sp.reads(dir, ds), True{}, reads) : {Sp.change.at(_, dir, own, mv, dep) == new : M.Dep}
      {==}

# LAW: a bit compared with itself is one
law bit_eq_self:
  for bit: Bool
  {J.bit.eq(bit, bit) == True{} : Bool}

def bit_eq_self(bit):
  match bit:
    case True{}:
      {==}
    case False{}:
      {==}

# LAW: two bits that compare as one are one
law bit_eq_true:
  for aa: Bool
  for bb: Bool
  for same: {J.bit.eq(aa, bb) == True{} : Bool}
  {aa == bb : Bool}

def bit_eq_true(aa, bb, same):
  match aa:
    case True{}:
      Equal.sym(Bool, bb, True{}, same)
    case False{}:
      Equal.sym(Bool, bb, False{}, Eq.not.true(bb, same))

# LAW: two sources that compare as one are one
law source_eq_true:
  for left: M.Source
  for right: M.Source
  for +same: {J.source.eq(left, right) == True{} : Bool}
  {left == right : M.Source}

def source_eq_true(left, right, same):
  match left:
    case M.Hub{+an}:
      match right:
        case M.Hub{+bn}:
          Equal.cong(String, M.Source, x => M.Hub{x}, an, bn, Str.string_eq_true(an, bn, same))
        case M.Git{+bu, +br, +bt, +bo, +bn, +bv}:
          Eq.bit.absurd(&2, {M.Hub{an} == M.Git{bu, br, bt, bo, bn, bv} : M.Source}, same)
        case M.Member{+bp, +bm}:
          Eq.bit.absurd(&2, {M.Hub{an} == M.Member{bp, bm} : M.Source}, same)
    case M.Git{+au, +ar, +at, +ao, +an, +av}:
      match right:
        case M.Hub{+bn}:
          Eq.bit.absurd(&2, {M.Git{au, ar, at, ao, an, av} == M.Hub{bn} : M.Source}, same)
        case M.Git{+bu, +br, +bt, +bo, +bn, +bv}:
          +ur = Bool.and(String.eq(au, bu), String.eq(ar, br))
          +to = Bool.and(String.eq(at, bt), String.eq(ao, bo))
          +nv = Bool.and(String.eq(an, bn), J.bit.eq(av, bv))
          +e1 : {Bool.and(ur, to) == True{} : Bool} = Eq.and.left(Bool.and(ur, to), nv, same)
          +e2 : {nv == True{} : Bool} = Eq.and.right(Bool.and(ur, to), nv, same)
          +e3 : {ur == True{} : Bool} = Eq.and.left(ur, to, e1)
          +e4 : {to == True{} : Bool} = Eq.and.right(ur, to, e1)
          %Str.string_eq_true(au, bu, Eq.and.left(String.eq(au, bu), String.eq(ar, br), e3))
            : {M.Git{au, ar, at, ao, an, av} == M.Git{_, br, bt, bo, bn, bv} : M.Source}
          %Str.string_eq_true(ar, br, Eq.and.right(String.eq(au, bu), String.eq(ar, br), e3))
            : {M.Git{au, ar, at, ao, an, av} == M.Git{au, _, bt, bo, bn, bv} : M.Source}
          %Str.string_eq_true(at, bt, Eq.and.left(String.eq(at, bt), String.eq(ao, bo), e4))
            : {M.Git{au, ar, at, ao, an, av} == M.Git{au, ar, _, bo, bn, bv} : M.Source}
          %Str.string_eq_true(ao, bo, Eq.and.right(String.eq(at, bt), String.eq(ao, bo), e4))
            : {M.Git{au, ar, at, ao, an, av} == M.Git{au, ar, at, _, bn, bv} : M.Source}
          %Str.string_eq_true(an, bn, Eq.and.left(String.eq(an, bn), J.bit.eq(av, bv), e2))
            : {M.Git{au, ar, at, ao, an, av} == M.Git{au, ar, at, ao, _, bv} : M.Source}
          %bit_eq_true(av, bv, Eq.and.right(String.eq(an, bn), J.bit.eq(av, bv), e2))
            : {M.Git{au, ar, at, ao, an, av} == M.Git{au, ar, at, ao, an, _} : M.Source}
          {==}
        case M.Member{+bp, +bm}:
          Eq.bit.absurd(&2, {M.Git{au, ar, at, ao, an, av} == M.Member{bp, bm} : M.Source}, same)
    case M.Member{+ap, +am}:
      match right:
        case M.Hub{+bn}:
          Eq.bit.absurd(&2, {M.Member{ap, am} == M.Hub{bn} : M.Source}, same)
        case M.Git{+bu, +br, +bt, +bo, +bn, +bv}:
          Eq.bit.absurd(&2, {M.Member{ap, am} == M.Git{bu, br, bt, bo, bn, bv} : M.Source}, same)
        case M.Member{+bp, +bm}:
          %Str.string_eq_true(ap, bp, Eq.and.left(String.eq(ap, bp), String.eq(am, bm), same))
            : {M.Member{ap, am} == M.Member{_, bm} : M.Source}
          %Str.string_eq_true(am, bm, Eq.and.right(String.eq(ap, bp), String.eq(am, bm), same))
            : {M.Member{ap, am} == M.Member{ap, _} : M.Source}
          {==}

def Laws.replaced_reads_back(dir, src, reads):
  source_eq_true(J.source.at(dir, Sp.source.from(dir, src)), src, reads)

def Laws.reads_hub(_dir, nv):
  Eq.string_eq_self(nv)

# LAW: a source that is the same from everywhere is read as it is
law anchor_fixed:
  for url: Bool
  for kept: Bool
  for +dir: String
  for +path: String
  for fixed: {Bool.or(url, kept) == True{} : Bool}
  {Bool.pick(String, url, path, Path.anchor.path(kept, dir, path)) == path : String}

def anchor_fixed(url, _kept, dir, path, fixed):
  match url:
    case True{}:
      {==}
    case False{}:
      %Equal.sym(Bool, _kept, True{}, fixed) : {Path.anchor.path(_, dir, path) == path : String}
      {==}

# LAW: the choice `anchor` makes is that one
law anchor_pick:
  for url: Bool
  for +dir: String
  for +path: String
  {Path.anchor.at(url, dir, path) == Bool.pick(String, url, path, Path.anchor.path(
    Bool.or(String.starts_with(path, "/"), String.starts_with(path, "git@")), dir, path)) : String}

def anchor_pick(url, _dir, _path):
  match url:
    case True{}:
      {==}
    case False{}:
      {==}

# LAW: a source compared with itself is one
law source_eq_self:
  for +url: String
  for +rev: String
  for +tag: String
  for +root: String
  for +nar: String
  for vend: Bool
  {J.source.eq(M.Git{url, rev, tag, root, nar, vend}, M.Git{url, rev, tag, root, nar, vend}) == True{} : Bool}

def source_eq_self(url, rev, tag, root, nar, vend):
  %Equal.sym(Bool, String.eq(url, url), True{}, Eq.string_eq_self(url))
    : {Bool.and(Bool.and(Bool.and(_, String.eq(rev, rev)), Bool.and(String.eq(tag, tag), String.eq(root, root))),
        Bool.and(String.eq(nar, nar), J.bit.eq(vend, vend))) == True{} : Bool}
  %Equal.sym(Bool, String.eq(rev, rev), True{}, Eq.string_eq_self(rev))
    : {Bool.and(Bool.and(_, Bool.and(String.eq(tag, tag), String.eq(root, root))),
        Bool.and(String.eq(nar, nar), J.bit.eq(vend, vend))) == True{} : Bool}
  %Equal.sym(Bool, String.eq(tag, tag), True{}, Eq.string_eq_self(tag))
    : {Bool.and(Bool.and(_, String.eq(root, root)), Bool.and(String.eq(nar, nar), J.bit.eq(vend, vend))) == True{}
      : Bool}
  %Equal.sym(Bool, String.eq(root, root), True{}, Eq.string_eq_self(root))
    : {Bool.and(_, Bool.and(String.eq(nar, nar), J.bit.eq(vend, vend))) == True{} : Bool}
  %Equal.sym(Bool, String.eq(nar, nar), True{}, Eq.string_eq_self(nar))
    : {Bool.and(_, J.bit.eq(vend, vend)) == True{} : Bool}
  bit_eq_self(vend)

def Laws.reads_fixed(dir, url, rev, tag, root, nar, vend, fixed):
  +kept = Bool.or(String.starts_with(url, "/"), String.starts_with(url, "git@"))
  +src : M.Source = M.Git{url, rev, tag, root, nar, vend}
  %Equal.sym(Bool, Path.fixed(url), True{}, fixed)
    : {J.source.eq(M.Git{Path.anchor(dir, Path.back.path(Bool.or(_, String.is_empty(dir)), dir, url)), rev, tag, root,
        nar, vend}, src) == True{} : Bool}
  %Equal.sym(String, Path.anchor(dir, url), Bool.pick(String, String.contains(url, "://"), url,
    Path.anchor.path(kept, dir, url)), anchor_pick(String.contains(url, "://"), dir, url))
    : {J.source.eq(M.Git{_, rev, tag, root, nar, vend}, src) == True{} : Bool}
  %Equal.sym(String, Bool.pick(String, String.contains(url, "://"), url, Path.anchor.path(kept, dir, url)), url,
    anchor_fixed(String.contains(url, "://"), kept, dir, url, fixed))
    : {J.source.eq(M.Git{_, rev, tag, root, nar, vend}, src) == True{} : Bool}
  source_eq_self(url, rev, tag, root, nar, vend)

# LAW: an `and` with a half that answered False is False
law over_other:
  for member: Bool
  for +full: Bool
  for +rest: Bool
  {Bool.and(member, Bool.and(Bool.and(full, False{}), rest)) == False{} : Bool}

def over_other(member, full, rest):
  match member:
    case True{}:
      %Equal.sym(Bool, Bool.and(full, False{}), False{}, Str.and_false(full)) : {Bool.and(_, rest) == False{} : Bool}
      {==}
    case False{}:
      {==}

def Laws.others_are_moved(dir, own, gone, olds, dep, other):
  +mv : Sp.Moving = Sp.Moving{olds, dep}
  +rest = Bool.and(Bool.not(Sp.settled(dir, own, dep)), Sp.reads(dir, M.source.dep(dep)))
  +member = Bool.not(Named.member.src(M.source.dep(own)))
  +full = Bool.not(String.is_empty(M.dep.hash(gone)))
  %Equal.sym(Bool, String.eq(M.dep.hash(own), M.dep.hash(gone)), False{}, other)
    : {Sp.change.at(Bool.and(member, Bool.and(Bool.and(full, _), rest)), dir, own, mv, dep)
      == Sp.repin(dir, own, mv) : M.Dep}
  %Equal.sym(Bool, Bool.and(member, Bool.and(Bool.and(full, False{}), rest)), False{}, over_other(member, full, rest))
    : {Sp.change.at(_, dir, own, mv, dep) == Sp.repin(dir, own, mv) : M.Dep}
  {==}

def Laws.none_replaced_all_moved(dir, own, olds, dep):
  +mv : Sp.Moving = Sp.Moving{olds, dep}
  +member = Bool.not(Named.member.src(M.source.dep(own)))
  %Equal.sym(Bool, Bool.and(member, False{}), False{}, Str.and_false(member))
    : {Sp.change.at(_, dir, own, mv, dep) == Sp.repin(dir, own, mv) : M.Dep}
  {==}

def Laws.change_member(dir, key, oh, oe, path, named, ch):
  match ch:
    case Sp.Change{+gone, mv}:
      match mv:
        case Sp.Moving{+olds, +dep}:
          repin_member(dir, key, oh, oe, path, named, Sp.Moving{olds, dep})

# LAW: an entry keeps its key whether or not the add replaces its package
law change_at_key:
  for hit: Bool
  for +dir: String
  for +own: M.Dep
  for +mv: Sp.Moving
  for +dep: M.Dep
  {M.dep.name(Sp.change.at(hit, dir, own, mv, dep)) == M.dep.name(own) : String}

def change_at_key(hit, dir, own, mv, dep):
  match hit:
    case True{}:
      match dep:
        case M.Dep{_n, _h, _e, _s}:
          {==}
    case False{}:
      repin_keeps_key(dir, own, mv)

def Laws.change_keeps_key(dir, own, ch):
  match ch:
    case Sp.Change{+gone, mv}:
      match mv:
        case Sp.Moving{+olds, +dep}:
          change_at_key(Sp.over(dir, own, gone, dep), dir, own, Sp.Moving{olds, dep}, dep)

# ---------------------------------------------------------------------------
# one ledger

# LAW: no name part is the one of an entry that names nothing
law part_blank:
  for part: String
  {Bool.and(Bool.not(String.is_empty(part)), String.eq("", part)) == False{} : Bool}

def part_blank(part):
  match part:
    case SNil{}:
      {==}
    case SCon{_c, _t}:
      {==}

# LAW: an entry that is not there is not moved
law blank_stays:
  for src: M.Source
  for +dep: M.Dep
  {Sp.repin.hub(src, "", M.Dep{"", "", "", M.Hub{""}}, dep) == M.Dep{"", "", "", M.Hub{""}} : M.Dep}

def blank_stays(src, dep):
  match src:
    case M.Hub{+nv}:
      %Equal.sym(Bool, Bool.and(Bool.not(String.is_empty(Named.hub.part(nv))), String.eq("", Named.hub.part(nv))),
        False{}, part_blank(Named.hub.part(nv)))
        : {Sp.repin.put(_, M.Dep{"", "", "", M.Hub{""}}, M.Hub{nv}, dep) == M.Dep{"", "", "", M.Hub{""}} : M.Dep}
      {==}
    case M.Git{_u, _r, _t, _o, _n, _v}:
      {==}
    case M.Member{_p, _n}:
      {==}

# LAW: whatever the add replaces
law blank_repin:
  for +dir: String
  for mv: Sp.Moving
  {Sp.repin(dir, M.Dep{"", "", "", M.Hub{""}}, mv) == M.Dep{"", "", "", M.Hub{""}} : M.Dep}

def blank_repin(dir, mv):
  match mv:
    case Sp.Moving{+olds, +dep}:
      at_keeps(Sp.held(olds, ""), dir, M.Dep{"", "", "", M.Hub{""}}, dep, blank_stays(M.source.dep(dep), dep))

# LAW: whatever package it replaces
law blank_change:
  for +dir: String
  for ch: Sp.Change
  {Sp.change(dir, M.Dep{"", "", "", M.Hub{""}}, ch) == M.Dep{"", "", "", M.Hub{""}} : M.Dep}

def blank_change(dir, ch):
  match ch:
    case Sp.Change{+gone, mv}:
      match mv:
        case Sp.Moving{+olds, +dep}:
          +none : M.Dep = M.Dep{"", "", "", M.Hub{""}}
          +hash = M.dep.hash(gone)
          %Equal.sym(Bool, Bool.and(Bool.not(String.is_empty(hash)), String.eq("", hash)), False{}, part_blank(hash))
            : {Sp.change.at(Bool.and(_, Bool.and(Bool.not(Sp.settled(dir, none, dep)),
                Sp.reads(dir, M.source.dep(dep)))), dir, none, Sp.Moving{olds, dep}, dep) == none : M.Dep}
          blank_repin(dir, Sp.Moving{olds, dep})

# LAW: the entry a search picks, moved, is the moved one it picks
law pick_change:
  for hit: Bool
  for +dir: String
  for +own: M.Dep
  for +rest: M.Dep
  for +ch: Sp.Change
  {M.find.pick(hit, Sp.change(dir, own, ch), Sp.change(dir, rest, ch))
    == Sp.change(dir, M.find.pick(hit, own, rest), ch) : M.Dep}

def pick_change(hit, _dir, _own, _rest, _dep):
  match hit:
    case True{}:
      {==}
    case False{}:
      {==}

def Laws.ledger_changes_each(dir, ds, ch, key):
  match ds:
    case []:
      Equal.sym(M.Dep, Sp.change(dir, M.Dep{"", "", "", M.Hub{""}}, ch), M.Dep{"", "", "", M.Hub{""}},
        blank_change(dir, ch))
    case +hd <> +tl:
      %Equal.sym(M.Dep, M.find.at(hd, M.find(tl, key), key),
        M.find.pick(String.eq(M.dep.name(hd), key), hd, M.find(tl, key)), M9.find_at(hd, M.find(tl, key), key))
        : {M.find.at(Sp.change(dir, hd, ch), M.find(Sp.changes(dir, tl, ch), key), key) == Sp.change(dir, _, ch)
          : M.Dep}
      %Equal.sym(M.Dep, M.find.at(Sp.change(dir, hd, ch), M.find(Sp.changes(dir, tl, ch), key), key),
        M.find.pick(String.eq(M.dep.name(Sp.change(dir, hd, ch)), key), Sp.change(dir, hd, ch),
          M.find(Sp.changes(dir, tl, ch), key)),
        M9.find_at(Sp.change(dir, hd, ch), M.find(Sp.changes(dir, tl, ch), key), key))
        : {_ == Sp.change(dir, M.find.pick(String.eq(M.dep.name(hd), key), hd, M.find(tl, key)), ch) : M.Dep}
      %Equal.sym(String, M.dep.name(Sp.change(dir, hd, ch)), M.dep.name(hd), Laws.change_keeps_key(dir, hd, ch))
        : {M.find.pick(String.eq(_, key), Sp.change(dir, hd, ch), M.find(Sp.changes(dir, tl, ch), key))
          == Sp.change(dir, M.find.pick(String.eq(M.dep.name(hd), key), hd, M.find(tl, key)), ch) : M.Dep}
      %Equal.sym(M.Dep, M.find(Sp.changes(dir, tl, ch), key), Sp.change(dir, M.find(tl, key), ch),
        Laws.ledger_changes_each(dir, tl, ch, key))
        : {M.find.pick(String.eq(M.dep.name(hd), key), Sp.change(dir, hd, ch), _)
          == Sp.change(dir, M.find.pick(String.eq(M.dep.name(hd), key), hd, M.find(tl, key)), ch) : M.Dep}
      pick_change(String.eq(M.dep.name(hd), key), dir, hd, M.find(tl, key), ch)

def Laws.ledger_keeps_rest(_dir, _name, _entry, _bin, _hub, _pubas, _pubver, _ds, _ts, _dep):
  {==}

def Laws.member_same_keeps_bytes(dir, book, ch, mm, rd, same):
  %Equal.sym(M.Read, Book.read(book), M.Good{mm}, rd)
    : {Sp.book.read(_, dir, book, ch, m => Rend.show(m)) == book : Book.Book}
  %Equal.sym(Bool, String.eq(Rend.show(Sp.change.ledger(dir, mm, ch)), Rend.show(mm)), True{}, same)
    : {Sp.book.put(_, book, Asks.book(Asks.show(Asks.written(Some{book}), Sp.change.ledger(dir, mm, ch)),
      Sp.change.ledger(dir, mm, ch))) == book : Book.Book}
  {==}

def Laws.member_moved_rendered(dir, book, ch, mm, rd, moved):
  %Equal.sym(M.Read, Book.read(book), M.Good{mm}, rd)
    : {Sp.book.read(_, dir, book, ch, m => Rend.show(m))
      == Asks.book(Asks.show(Asks.written(Some{book}), Sp.change.ledger(dir, mm, ch)),
      Sp.change.ledger(dir, mm, ch)) : Book.Book}
  %Equal.sym(Bool, String.eq(Rend.show(Sp.change.ledger(dir, mm, ch)), Rend.show(mm)), False{}, moved)
    : {Sp.book.put(_, book, Asks.book(Asks.show(Asks.written(Some{book}), Sp.change.ledger(dir, mm, ch)),
      Sp.change.ledger(dir, mm, ch)))
      == Asks.book(Asks.show(Asks.written(Some{book}), Sp.change.ledger(dir, mm, ch)),
      Sp.change.ledger(dir, mm, ch)) : Book.Book}
  {==}

# ---------------------------------------------------------------------------
# every ledger under the root

def Laws.found_member(dirs, at, book, tl, ch, ledger, own, yes):
  %Equal.sym(Maybe<&2, WWorkspace.Ledger>, WWorkspace.ledger.of(at, Book.text(book)), Some{ledger}, own)
    : {Sp.found.at(_, dirs, at, book, ch) <> Sp.founds(tl, dirs, ch)
      == J.Found{at, Sp.member.book(WWorkspace.segs.text(WWorkspace.ledger.dir(ledger)), book, ch)}
        <> Sp.founds(tl, dirs, ch) : List<&2, J.Found>}
  %Equal.sym(Bool, WWorkspace.has(dirs, WWorkspace.ledger.dir(ledger)), True{}, yes)
    : {Sp.found.put(_, WWorkspace.segs.text(WWorkspace.ledger.dir(ledger)), at, book, ch) <> Sp.founds(tl, dirs, ch)
      == J.Found{at, Sp.member.book(WWorkspace.segs.text(WWorkspace.ledger.dir(ledger)), book, ch)}
        <> Sp.founds(tl, dirs, ch) : List<&2, J.Found>}
  {==}

def Laws.found_other(dirs, at, book, tl, ch, ledger, own, no):
  %Equal.sym(Maybe<&2, WWorkspace.Ledger>, WWorkspace.ledger.of(at, Book.text(book)), Some{ledger}, own)
    : {Sp.found.at(_, dirs, at, book, ch) <> Sp.founds(tl, dirs, ch)
      == J.Found{at, book} <> Sp.founds(tl, dirs, ch) : List<&2, J.Found>}
  %Equal.sym(Bool, WWorkspace.has(dirs, WWorkspace.ledger.dir(ledger)), False{}, no)
    : {Sp.found.put(_, WWorkspace.segs.text(WWorkspace.ledger.dir(ledger)), at, book, ch) <> Sp.founds(tl, dirs, ch)
      == J.Found{at, book} <> Sp.founds(tl, dirs, ch) : List<&2, J.Found>}
  {==}

def Laws.ledger_written(name, at, old, new, rest, ne):
  %Equal.sym(Bool, String.eq(new, old), False{}, ne)
    : {Sp.write.put(_, name, at, new, rest) == P.Write{at, new} <> (P.Say{Sp.says(name, at)} <> rest)
      : List<&2, P.Effect>}
  {==}

def Laws.ledger_not_written(name, at, text, rest):
  %Equal.sym(Bool, String.eq(text, text), True{}, Eq.string_eq_self(text))
    : {Sp.write.put(_, name, at, text, rest) == rest : List<&2, P.Effect>}
  {==}

def Laws.founds_written(_name, _at, _old, _new, _os, _ns):
  {==}

# ---------------------------------------------------------------------------
# the imports

def Laws.ledger_moves_imports(_dir, _own, _tl, _dep):
  {==}

# LAW: a move put in front of others, or not, keeps every one of them
law put_keeps:
  for held: Bool
  for +hd: U.Swap
  for +rest: List<&2, U.Swap>
  for +sw: U.Swap
  for +yes: {Mvs.has(rest, sw) == True{} : Bool}
  {Mvs.has(Mvs.join.put(held, hd, rest), sw) == True{} : Bool}

def put_keeps(held, hd, rest, sw, yes):
  match held:
    case True{}:
      yes
    case False{}:
      %Equal.sym(Bool, Mvs.has(rest, sw), True{}, yes) : {Bool.or(Mvs.same(hd, sw), _) == True{} : Bool}
      or_true(Mvs.same(hd, sw))

def Laws.join_keeps_rest(ss, rest, sw, held):
  match ss:
    case []:
      held
    case +hd <> +tl:
      put_keeps(Mvs.has(Mvs.join(tl, rest), hd), hd, Mvs.join(tl, rest), sw, Laws.join_keeps_rest(tl, rest, sw, held))

# LAW: two moves that compare as one are one
law same_eq:
  for +a: U.Swap
  for +b: U.Swap
  for +e: {Mvs.same(a, b) == True{} : Bool}
  {a == b : U.Swap}

def same_eq(a, b, e):
  match a:
    case U.Swap{+ao, +an}:
      match b:
        case U.Swap{+bo, +bn}:
          Equal.trans(U.Swap, U.Swap{ao, an}, U.Swap{bo, an}, U.Swap{bo, bn},
            Equal.cong(String, U.Swap, x => U.Swap{x, an}, ao, bo,
              Str.string_eq_true(ao, bo, Eq.and.left(String.eq(ao, bo), String.eq(an, bn), e))),
            Equal.cong(String, U.Swap, x => U.Swap{bo, x}, an, bn,
              Str.string_eq_true(an, bn, Eq.and.right(String.eq(ao, bo), String.eq(an, bn), e))))

# LAW: a move put in front of others is held, by them when they held it
law put_holds:
  for held: Bool
  for +hd: U.Swap
  for +rest: List<&2, U.Swap>
  for +sw: U.Swap
  for eh: {Mvs.has(rest, hd) == held : Bool}
  for +one: {Mvs.same(hd, sw) == True{} : Bool}
  {Mvs.has(Mvs.join.put(held, hd, rest), sw) == True{} : Bool}

def put_holds(held, hd, rest, sw, eh, one):
  match held:
    case True{}:
      %same_eq(hd, sw, one) : {Mvs.has(rest, _) == True{} : Bool}
      eh
    case False{}:
      %Equal.sym(Bool, Mvs.same(hd, sw), True{}, one) : {Bool.or(_, Mvs.has(rest, sw)) == True{} : Bool}
      {==}

# LAW: a move of the joined list is held, whichever of its moves it is, when
# the join of the moves after the first holds each of them
law join_holds_arm:
  for one: Bool
  for +hd: U.Swap
  for +tl: List<&2, U.Swap>
  for +rest: List<&2, U.Swap>
  for +sw: U.Swap
  for +eo: {Mvs.same(hd, sw) == one : Bool}
  for held: {Bool.or(one, Mvs.has(tl, sw)) == True{} : Bool}
  for ih: {Mvs.has(tl, sw) == True{} : Bool} -> {Mvs.has(Mvs.join(tl, rest), sw) == True{} : Bool}
  {Mvs.has(Mvs.join(hd <> tl, rest), sw) == True{} : Bool}

def join_holds_arm(one, hd, tl, rest, sw, eo, held, ih):
  match one:
    case True{}:
      put_holds(Mvs.has(Mvs.join(tl, rest), hd), hd, Mvs.join(tl, rest), sw, {==}, eo)
    case False{}:
      put_keeps(Mvs.has(Mvs.join(tl, rest), hd), hd, Mvs.join(tl, rest), sw, ih(held))

def Laws.join_holds_each(ss, rest, sw, held):
  match ss:
    case []:
      Eq.bit.absurd(&2, {Mvs.has(Mvs.join([], rest), sw) == True{} : Bool}, held)
    case +hd <> +tl:
      join_holds_arm(Mvs.same(hd, sw), hd, tl, rest, sw, {==}, held, e => Laws.join_holds_each(tl, rest, sw, e))
