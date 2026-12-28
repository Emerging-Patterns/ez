# what an upgrade follows, and what the hub's answer makes of the search for a
# newer version
import Base
import ../../src/check/eq.bend as Eq
import ../../src/ez/named.bend as Named
import ../../src/hub/newest.bend as New
import ../../src/ledger/manifest.bend as M
import ../../src/ledger/upgrade.bend as U
import ../../src/lock/up.bend as Up
import ../../laws/defs/HubFollowed.bend as D3
import ../../laws/defs/LockInputs.bend as D1
import ./UpgradeKeepsNames.bend as M1

# ---------------------------------------------------------------------------
# what `followed` says of an entry

# LAW: it was asked about
law fo_chosen:
  for +only: String
  for +name: String
  for +src: M.Source
  for fo: {D3.followed(only, name, src) == True{} : Bool}
  {U.chosen(only, name) == True{} : Bool}

def fo_chosen(only, name, src, fo):
  Eq.and.left(U.chosen(only, name), Bool.not(String.is_empty(D1.hub.version(src))),
    Eq.and.left(Bool.and(U.chosen(only, name), Bool.not(String.is_empty(D1.hub.version(src)))),
      Bool.or(Bool.not(String.is_empty(only)), String.eq(name, Named.hub.part(D1.hub.version(src)))), fo))

# LAW: it is at a hub version
law fo_full:
  for +only: String
  for +name: String
  for +src: M.Source
  for fo: {D3.followed(only, name, src) == True{} : Bool}
  {String.is_empty(D1.hub.version(src)) == False{} : Bool}

def fo_full(only, name, src, fo):
  Eq.not.true(String.is_empty(D1.hub.version(src)),
    Eq.and.right(U.chosen(only, name), Bool.not(String.is_empty(D1.hub.version(src))),
      Eq.and.left(Bool.and(U.chosen(only, name), Bool.not(String.is_empty(D1.hub.version(src)))),
        Bool.or(Bool.not(String.is_empty(only)), String.eq(name, Named.hub.part(D1.hub.version(src)))), fo)))

# LAW: and `--package` names it, or it has its package's name
law fo_named:
  for +only: String
  for +name: String
  for +src: M.Source
  for fo: {D3.followed(only, name, src) == True{} : Bool}
  {Bool.or(Bool.not(String.is_empty(only)), String.eq(name, Named.hub.part(D1.hub.version(src)))) == True{} : Bool}

def fo_named(only, name, src, fo):
  Eq.and.right(Bool.and(U.chosen(only, name), Bool.not(String.is_empty(D1.hub.version(src)))),
    Bool.or(Bool.not(String.is_empty(only)), String.eq(name, Named.hub.part(D1.hub.version(src)))), fo)

# ---------------------------------------------------------------------------
# what the hub's answer makes of the search

# LAW: the search for a newer version, once the hub answered
law newer_said:
  for +rs: List<&2, Up.Reply>
  for +hub: String
  for +was: String
  for +text: String
  for +nv: String
  for +hash: String
  for said: {Up.text.said(rs, Up.HubName{hub, Named.hub.part(was)}) == Up.Said{text} : Up.Said}
  for newest: {New.latest(text) == New.Latest{nv, hash} : New.Latest}
  {Up.newer(rs, hub, was) == Up.newer.other(String.eq(nv, was), rs, hub, Named.hub.part(was), nv, hash) : Up.Newer}

def newer_said(rs, hub, was, text, nv, hash, said, newest):
  %Equal.sym(Up.Said, Up.text.said(rs, Up.HubName{hub, Named.hub.part(was)}), Up.Said{text}, said)
    : {Up.newer.said(_, rs, hub, was) == Up.newer.other(String.eq(nv, was), rs, hub, Named.hub.part(was), nv, hash)
      : Up.Newer}
  %Equal.sym(New.Latest, New.latest(text), New.Latest{nv, hash}, newest)
    : {Up.newer.latest(_, rs, hub, was) == Up.newer.other(String.eq(nv, was), rs, hub, Named.hub.part(was), nv, hash)
      : Up.Newer}
  {==}

# LAW: the search for a newer version, when the hub names another one
law newer_other:
  for +rs: List<&2, Up.Reply>
  for +hub: String
  for +was: String
  for +text: String
  for +nv: String
  for +hash: String
  for said: {Up.text.said(rs, Up.HubName{hub, Named.hub.part(was)}) == Up.Said{text} : Up.Said}
  for newest: {New.latest(text) == New.Latest{nv, hash} : New.Latest}
  for other: {String.eq(nv, was) == False{} : Bool}
  {Up.newer(rs, hub, was)
    == Up.newer.named(Up.newer.ok(Named.hub.part(was), nv, hash), rs, hub, Named.hub.part(was), nv, hash) : Up.Newer}

def newer_other(rs, hub, was, text, nv, hash, said, newest, other):
  Equal.trans(Up.Newer, Up.newer(rs, hub, was),
    Up.newer.other(String.eq(nv, was), rs, hub, Named.hub.part(was), nv, hash),
    Up.newer.named(Up.newer.ok(Named.hub.part(was), nv, hash), rs, hub, Named.hub.part(was), nv, hash),
    newer_said(rs, hub, was, text, nv, hash, said, newest),
    Equal.cong(Bool, Up.Newer, x => Up.newer.other(x, rs, hub, Named.hub.part(was), nv, hash), String.eq(nv, was),
      False{}, other))

# LAW: a version that is not followed is none
law unfollowed_none:
  for named: Bool
  for +nv: String
  for no: {Bool.and(Bool.not(String.is_empty(nv)), named) == False{} : Bool}
  {String.is_empty(Bool.pick(String, named, nv, "")) == True{} : Bool}

def unfollowed_none(named, nv, no):
  match named:
    case True{}:
      match nv:
        case SNil{}:
          {==}
        case SCon{_h, _t}:
          Eq.bit.absurd2(&2, {False{} == True{} : Bool}, no)
    case False{}:
      {==}

# LAW: one that is not followed is held
law unfollowed_held:
  for sel: Bool
  for src: M.Source
  for +only: String
  for +name: String
  for hub: {M.source.is_git(src) == False{} : Bool}
  for no: {Bool.and(Bool.and(sel, Bool.not(String.is_empty(D1.hub.version(src)))),
    Bool.or(Bool.not(String.is_empty(only)), String.eq(name, Named.hub.part(D1.hub.version(src))))) == False{} : Bool}
  {M1.held.at(sel, src, String.is_empty(only), name) == True{} : Bool}

def unfollowed_held(sel, src, only, name, hub, no):
  match sel:
    case True{}:
      match src:
        case M.Hub{+nv}:
          unfollowed_none(Bool.or(Bool.not(String.is_empty(only)), String.eq(name, Named.hub.part(nv))), nv, no)
        case M.Git{_url, _rev, _tag, _root, _nar, _vend}:
          Eq.bit.absurd2(&2, {False{} == True{} : Bool}, hub)
        case M.Member{_path, _nv}:
          {==}
    case False{}:
      {==}
