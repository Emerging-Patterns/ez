# proofs of laws/WorkspaceRootKeepsSharedPins.bend
import Base
import ../src/check/eq.bend as Eq
import ../src/check/str.bend as Str
import ../src/ledger/manifest.bend as M
import ../src/lock/lock.bend as L
import ../src/lock/book.bend as Book
import ../src/ws/shared.bend as Sh
import ../laws/WorkspaceRootKeepsSharedPins.bend as Laws

# a record put or left out, and then the search for another name's
law other_skipped:
  for keep: Bool
  for +n: String
  for +hash: String
  for +entry: String
  for +src: M.Source
  for +rest: List<&2, M.Dep>
  for +ds: List<&2, M.Dep>
  for +name: String
  for +miss: {String.eq(n, name) == False{} : Bool}
  {M.find(List.append(&2, M.Dep,
      Bool.pick(List<&2, M.Dep>, keep, M.Dep{n, hash, entry, src} <> rest, rest), ds), name)
    == M.find(List.append(&2, M.Dep, rest, ds), name) : M.Dep}

def other_skipped(keep, n, hash, entry, src, rest, ds, name, miss):
  match keep:
    case True{}:
      %Equal.sym(Bool, String.eq(n, name), False{}, miss)
        : {M.find.pick(_, M.Dep{n, hash, entry, src}, M.find(List.append(&2, M.Dep, rest, ds), name))
          == M.find(List.append(&2, M.Dep, rest, ds), name) : M.Dep}
      {==}
    case False{}:
      {==}

# what is found among the shared records and then `ds`: the record there was,
# when there was one, and otherwise what `ds` has
law found_shared:
  for recs: List<&2, M.Dep>
  for +ds: List<&2, M.Dep>
  for +shared: List<&2, M.Dep>
  for +name: String
  for +sharing: {Sh.has(shared, name) == True{} : Bool}
  {M.find(List.append(&2, M.Dep, Sh.pins(recs, shared), ds), name)
    == Bool.pick(M.Dep, Sh.has(recs, name), M.find(recs, name), M.find(ds, name)) : M.Dep}

# the head's name is the one looked for, or it is not
law kept_at:
  for hit: Bool
  for +n: String
  for +hash: String
  for +entry: String
  for +src: M.Source
  for +tl: List<&2, M.Dep>
  for +ds: List<&2, M.Dep>
  for +shared: List<&2, M.Dep>
  for +name: String
  for +ev: {String.eq(n, name) == hit : Bool}
  for +sharing: {Sh.has(shared, name) == True{} : Bool}
  for ih: {M.find(List.append(&2, M.Dep, Sh.pins(tl, shared), ds), name)
    == Bool.pick(M.Dep, Sh.has(tl, name), M.find(tl, name), M.find(ds, name)) : M.Dep}
  {M.find(List.append(&2, M.Dep, Sh.pins(M.Dep{n, hash, entry, src} <> tl, shared), ds), name)
    == Bool.pick(M.Dep, Bool.or(hit, Sh.has(tl, name)), M.find(M.Dep{n, hash, entry, src} <> tl, name),
      M.find(ds, name)) : M.Dep}

def kept_at(hit, n, hash, entry, src, tl, ds, shared, name, ev, sharing, ih):
  match hit:
    case True{}:
      %Equal.sym(String, n, name, Str.string_eq_true(n, name, ev))
        : {M.find(List.append(&2, M.Dep, Sh.pins(M.Dep{_, hash, entry, src} <> tl, shared), ds), name)
          == M.find(M.Dep{_, hash, entry, src} <> tl, name) : M.Dep}
      %Equal.sym(Bool, Sh.has(shared, name), True{}, sharing)
        : {M.find(List.append(&2, M.Dep, Bool.pick(List<&2, M.Dep>, _, M.Dep{name, hash, entry, src}
            <> Sh.pins(tl, shared), Sh.pins(tl, shared)), ds), name)
          == M.find(M.Dep{name, hash, entry, src} <> tl, name) : M.Dep}
      %Equal.sym(Bool, String.eq(name, name), True{}, Eq.string_eq_self(name))
        : {M.find.pick(_, M.Dep{name, hash, entry, src},
              M.find(List.append(&2, M.Dep, Sh.pins(tl, shared), ds), name))
            == M.find.pick(_, M.Dep{name, hash, entry, src}, M.find(tl, name)) : M.Dep}
      {==}
    case False{}:
      %Equal.sym(M.Dep, M.find(List.append(&2, M.Dep, Sh.pins(M.Dep{n, hash, entry, src} <> tl, shared), ds), name),
        M.find(List.append(&2, M.Dep, Sh.pins(tl, shared), ds), name),
        other_skipped(Sh.has(shared, n), n, hash, entry, src, Sh.pins(tl, shared), ds, name, ev))
        : {_ == Bool.pick(M.Dep, Sh.has(tl, name), M.find(M.Dep{n, hash, entry, src} <> tl, name), M.find(ds, name))
          : M.Dep}
      %Equal.sym(Bool, String.eq(n, name), False{}, ev)
        : {M.find(List.append(&2, M.Dep, Sh.pins(tl, shared), ds), name)
          == Bool.pick(M.Dep, Sh.has(tl, name), M.find.pick(_, M.Dep{n, hash, entry, src}, M.find(tl, name)),
            M.find(ds, name)) : M.Dep}
      ih

def found_shared(recs, ds, shared, name, sharing):
  match recs:
    case []:
      {==}
    case M.Dep{+n, +hash, +entry, +src} <> +tl:
      kept_at(String.eq(n, name), n, hash, entry, src, tl, ds, shared, name, {==}, sharing,
        found_shared(tl, ds, shared, name, sharing))

def Laws.shared_pin_kept(recs, ds, shared, name, sharing, held):
  Equal.trans(M.Dep, M.find(List.append(&2, M.Dep, Sh.pins(recs, shared), ds), name),
    Bool.pick(M.Dep, Sh.has(recs, name), M.find(recs, name), M.find(ds, name)), M.find(recs, name),
    found_shared(recs, ds, shared, name, sharing),
    Equal.cong(Bool, M.Dep, bb => Bool.pick(M.Dep, bb, M.find(recs, name), M.find(ds, name)),
      Sh.has(recs, name), True{}, held))

def Laws.unshared_pin_dropped(hd, tl, shared, not):
  %Equal.sym(Bool, Sh.has(shared, M.dep.name(hd)), False{}, not)
    : {Bool.pick(List<&2, M.Dep>, _, hd <> Sh.pins(tl, shared), Sh.pins(tl, shared)) == Sh.pins(tl, shared)
      : List<&2, M.Dep>}
  {==}

def Laws.root_ledger_pinned(_text, _dir, _ds, _ts, _was, _wdir, _recs, _wts, _shared):
  {==}
