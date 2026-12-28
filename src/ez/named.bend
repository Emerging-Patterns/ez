# ez/named: the name `ez add` records a dependency under, in the order cargo
# names one. A source the ledger already holds keeps the name the ledger gave
# it. Otherwise a package that is an ez project is named by its own
# `[package] name`, when that is a TOML bare key; otherwise a repository by its
# own name, and a directory by the directory's. The entry file names nothing,
# because most packages call theirs `main.bend`, and two of them would share
# one `[deps.main]`. A name the ledger gives to another source is refused
# rather than written over, unless `--rename` asks for that very name: then
# the add takes that one's place, as `cargo add --rename` does. An entry for a
# workspace member is never replaced so.
#
# A ledger may record a package more than once, each version under a name of
# its own, as cargo's `package` key allows: `--rename` adds one, or says which
# one an add replaces. An add that leaves that open is refused, and so is the
# same version under a second name (laws/DependencyNameChosen.bend).
import Base
import ../ledger/manifest.bend as M
import ../ez/target.bend as Tgt
import ../pkg/pkg.bend as K

# a text walked from its end: whether a slash has been passed yet, and what
# lies after the last one
type Seen is Data:
  Seen{slash: Bool, last: String}

# one char in front of what was seen, when no slash has been passed yet
def last.at(slash: Bool, ch: Char, rest: String) -> Seen:
  match slash:
    case True{}:
      Seen{True{}, rest}
    case False{}:
      Seen{False{}, SCon{ch, rest}}

# one char in front of what was seen. Once a slash has been passed, nothing
# further left changes the answer.
def last.step(+ch: Char, seen: Seen) -> Seen:
  Seen{slash, rest} = seen
  match slash:
    case True{}:
      Seen{True{}, rest}
    case False{}:
      last.at(Char.is_eq(ch, '/'), ch, rest)

# the text after its last slash, and whether it had one
def last(text: String) -> Seen:
  match text:
    case SNil{}:
      Seen{False{}, ""}
    case SCon{+h, t}:
      last.step(h, last(t))

# what lies after the last slash
def leaf.of(seen: Seen) -> String:
  Seen{_slash, rest} = seen
  rest

# the last component of a path, a slug or a url
def leaf(text: String) -> String:
  leaf.of(last(text))

# the name a source gives itself. A remote is its slug's last component, which
# is the repository with any `.git` already off; a path is the last component
# of the directory it was resolved to.
def called(place: Tgt.Place, +url: String) -> String:
  match place:
    case Tgt.Bad{_why}:
      ""
    case Tgt.Local{_path}:
      leaf(url)
    case Tgt.Remote{_url, slug}:
      leaf(slug)

# one char of a key, with the rest still to be asked about. The rest arrives
# as a thunk, so a char that ends the key ends the walk.
def bare.step(ok: Bool, rest: Unit -> Bool) -> Bool:
  match ok:
    case True{}:
      rest(Unit{})
    case False{}:
      False{}

# the rest of a TOML bare key: letters, digits, `-` and `_`
def bare.rest(text: String) -> Bool:
  match text:
    case SNil{}:
      True{}
    case SCon{+h, t}:
      bare.step(Tgt.plain.at(h), _u => bare.rest(t))

# a TOML bare key: at least one char, each a letter, a digit, `-` or `_`. Only
# such a name can stand in `[deps.<name>]` unquoted.
def bare(text: String) -> Bool:
  match text:
    case SNil{}:
      False{}
    case SCon{+h, t}:
      bare.step(Tgt.plain.at(h), _u => bare.rest(t))

# whether a source is this git url
def from(src: M.Source, +url: String) -> Bool:
  match src:
    case M.Hub{_named}:
      False{}
    case M.Git{u, _rev, _tag, _root, _nar, _vend}:
      String.eq(u, url)
    case M.Member{_path, _named}:
      False{}

# a dependency's name when it is this source, or the answer further on
def had.at(same: Bool, name: String, rest: String) -> String:
  match same:
    case True{}:
      name
    case False{}:
      rest

# the name the ledger already gives this url, first in document order, or the
# fresh one when it gives none. A re-add is then the same entry, whatever the
# ledger called it.
def had(ds: List<&2, M.Dep>, +url: String, fresh: String) -> String:
  match ds:
    case []:
      fresh
    case h <> t:
      M.Dep{n, _h, _e, s} = h
      had.at(from(s, url), n, had(t, url, fresh))

# the package's own name when it is a bare key, or the name its source gives
# it. A name that could not stand as a key falls through, not refused.
def own(+pkg: String, +fresh: String) -> String:
  Bool.pick(String, bare(pkg), pkg, fresh)

# the name a dependency is recorded under: the ledger's for this source, else
# the package's own, else its source's
def name(ds: List<&2, M.Dep>, +url: String, +pkg: String, +fresh: String) -> String:
  had(ds, url, own(pkg, fresh))

# the first dependency of this name, asked whether it is another source
def clash.at(hit: Bool, src: M.Source, +url: String, rest: Bool) -> Bool:
  match hit:
    case True{}:
      Bool.not(from(src, url))
    case False{}:
      rest

# whether the ledger gives this name to a source other than this url. A hub
# dependency of the name is another source too.
def clash(ds: List<&2, M.Dep>, +name: String, +url: String) -> Bool:
  match ds:
    case []:
      False{}
    case h <> t:
      M.Dep{n, _h, _e, s} = h
      clash.at(String.eq(n, name), s, url, clash(t, name, url))

# whether a source is a workspace member
def member.src(src: M.Source) -> Bool:
  match src:
    case M.Hub{_named}:
      False{}
    case M.Git{_u, _rev, _tag, _root, _nar, _vend}:
      False{}
    case M.Member{_path, _named}:
      True{}

# whether the ledger gives this name to a workspace member
def member(ds: List<&2, M.Dep>, +name: String) -> Bool:
  member.src(M.source.dep(M.find(ds, name)))

# why a name the ledger has is not this add's to take, or nothing when it is.
# A workspace member keeps its name. Another source's is taken only when
# `--rename` asks for it, so that none is replaced unasked.
def taken.why(member: Bool, clash: Bool, +name: String, +rename: String) -> String:
  Bool.pick(String, member,
    "ez: deps." ++ name ++ " in ez.toml is a member of this workspace; give --rename a new name",
    Bool.pick(String, Bool.and(String.is_empty(rename), clash),
      "ez: ez.toml already has a deps." ++ name ++ " from another source; put this one in its " ++
        "place with --rename " ++ name ++ ", or give --rename a new name to keep both",
      ""))

# why a name cannot be recorded, or nothing when it can
def why(+ds: List<&2, M.Dep>, +name: String, +url: String, +rename: String) -> String:
  +taken = taken.why(member(ds, name), clash(ds, name, url), name, rename)
  Bool.pick(String, String.is_empty(name), "ez: " ++ url ++ " has no name to record it under", taken)

# `--rename`, the way `cargo add --rename` works: when it is given, it is the
# name, ahead of every rule above
def as(ds: List<&2, M.Dep>, +url: String, +rename: String, +pkg: String, +fresh: String) -> String:
  +named = name(ds, url, pkg, fresh)
  Bool.pick(String, String.is_empty(rename), named, rename)

# a `--rename` that can stand as a key, or none at all
def renamed.ok(+rename: String) -> Bool:
  Bool.or(String.is_empty(rename), bare(rename))

# a name in front of the rest, once it is known whether it is one of them
def names.put(hit: Bool, name: String, rest: List<&2, String>) -> List<&2, String>:
  match hit:
    case True{}:
      name <> rest
    case False{}:
      rest

# every name the ledger gives this url, in document order
def names(ds: List<&2, M.Dep>, +url: String) -> List<&2, String>:
  match ds:
    case []:
      []
    case h <> t:
      M.Dep{n, _h, _e, s} = h
      names.put(from(s, url), n, names(t, url))

# whether there is more than one name
def many(ns: List<&2, String>) -> Bool:
  match ns:
    case []:
      False{}
    case _h <> t:
      match t:
        case []:
          False{}
        case _k <> _r:
          True{}

# whether an add leaves open which dependency it replaces: the ledger records
# the package under more than one name, and no `--rename` says which
def open(ns: List<&2, String>, +rename: String) -> Bool:
  Bool.and(String.is_empty(rename), many(ns))

# names as they are said: `deps.a, deps.b`
def listed(ns: List<&2, String>) -> String:
  "deps." ++ String.join(ns, ", deps.")

# why an add that leaves it open is refused
def open.why(+what: String, ns: List<&2, String>) -> String:
  "ez: ez.toml records " ++ what ++ " more than once, as " ++ listed(ns) ++
    "; say which to replace with --rename, or give --rename a new name to keep them all"

# why the same version under a second name is refused
def held.why(+what: String, +old: String, +name: String) -> String:
  "ez: " ++ what ++ " is already recorded as deps." ++ old ++
    "; remove it first to record it as " ++ name

# whether a source is this url at this commit. No commit is none, before the
# ref is resolved.
def from.at(src: M.Source, +url: String, +rev: String) -> Bool:
  match src:
    case M.Hub{_named}:
      False{}
    case M.Git{u, r, _tag, _root, _nar, _vend}:
      Bool.and(Bool.not(String.is_empty(rev)), Bool.and(String.eq(u, url), String.eq(r, rev)))
    case M.Member{_path, _named}:
      False{}

# another name the ledger records this package under, at this commit and from
# this entry file, first in document order, "" for none
def held(ds: List<&2, M.Dep>, +name: String, +url: String, +rev: String, +entry: String) -> String:
  match ds:
    case []:
      ""
    case h <> t:
      M.Dep{+n, _h, e, s} = h
      had.at(Bool.and(Bool.not(String.eq(n, name)), Bool.and(String.eq(e, entry), from.at(s, url, rev))),
        n, held(t, name, url, rev, entry))

# why a name cannot be recorded when `--rename` may have been given, or
# nothing when it can. `rev` and `entry` are "" until they are known.
def why.as(
  +ds: List<&2, M.Dep>,
  +name: String,
  +url: String,
  +rev: String,
  +entry: String,
  +rename: String
) -> String:
  +all = names(ds, url)
  +old = held(ds, name, url, rev, entry)
  +other = why(ds, name, url, rename)
  Bool.pick(String, renamed.ok(rename),
    Bool.pick(String, open(all, rename), open.why(url, all),
      Bool.pick(String, String.is_empty(old), other, held.why(url ++ " at " ++ rev, old, name))),
    "ez: --rename " ++ rename ++ " is not a TOML bare key " ++
      "(letters, digits, `-` and `_`)")

# ---------------------------------------------------------------------------
# a hub package added by its `<name>@<version>`

# the name part of a `<name>@<version>`, what comes before its `@`. It is
# a-z, 0-9 and `-`, so it is a TOML bare key as it is.
def hub.part(+nv: String) -> String:
  K.word(String.split(nv, '@'), 0n)

# whether a source is a hub package added by a name with this name part,
# whatever its version
def hub.from(src: M.Source, +part: String) -> Bool:
  match src:
    case M.Hub{named}:
      String.eq(hub.part(named), part)
    case M.Git{_u, _rev, _tag, _root, _nar, _vend}:
      False{}
    case M.Member{_path, _named}:
      False{}

# the name the ledger already gives a hub package of this name part, first in
# document order, or "" when it gives none. Adding another version of a name
# is then the same entry, as re-adding a git dependency at a new tag is.
def hub.had(ds: List<&2, M.Dep>, +part: String) -> String:
  match ds:
    case []:
      ""
    case h <> t:
      M.Dep{n, _h, _e, s} = h
      had.at(hub.from(s, part), n, hub.had(t, part))

# the name a hub package is recorded under: `--rename` when it is given, else
# the ledger's for this name part, else the name part itself
def hub.key(ds: List<&2, M.Dep>, +part: String, +rename: String) -> String:
  +old = hub.had(ds, part)
  Bool.pick(String, String.is_empty(rename),
    Bool.pick(String, String.is_empty(old), part, old), rename)

# the first dependency of this name, asked whether it is another source
def hub.clash.at(hit: Bool, src: M.Source, +part: String, rest: Bool) -> Bool:
  match hit:
    case True{}:
      Bool.not(hub.from(src, part))
    case False{}:
      rest

# whether the ledger gives this name to anything but a hub package of this
# name part: a git dependency, or one added by its hash
def hub.clash(ds: List<&2, M.Dep>, +name: String, +part: String) -> Bool:
  match ds:
    case []:
      False{}
    case h <> t:
      M.Dep{n, _h, _e, s} = h
      hub.clash.at(String.eq(n, name), s, part, hub.clash(t, name, part))

# every name the ledger gives a hub package of this name part, in document
# order
def hub.names(ds: List<&2, M.Dep>, +part: String) -> List<&2, String>:
  match ds:
    case []:
      []
    case h <> t:
      M.Dep{n, _h, _e, s} = h
      names.put(hub.from(s, part), n, hub.names(t, part))

# whether a source is a hub package added by this `<name>@<version>`
def hub.from.at(src: M.Source, +nv: String) -> Bool:
  match src:
    case M.Hub{named}:
      String.eq(named, nv)
    case M.Git{_u, _rev, _tag, _root, _nar, _vend}:
      False{}
    case M.Member{_path, _named}:
      False{}

# another name the ledger records this very version under, first in document
# order, "" for none
def hub.held(ds: List<&2, M.Dep>, +name: String, +nv: String) -> String:
  match ds:
    case []:
      ""
    case h <> t:
      M.Dep{+n, _h, _e, s} = h
      had.at(Bool.and(Bool.not(String.eq(n, name)), hub.from.at(s, nv)), n, hub.held(t, name, nv))

# why a hub package cannot be recorded under a name, or nothing when it can:
# a `--rename` that is no key, an add that leaves open which version it
# replaces, a version the ledger records under another name, or a name that is
# not this add's to take
def hub.why(+ds: List<&2, M.Dep>, +name: String, +nv: String, +rename: String) -> String:
  +part = hub.part(nv)
  +all = hub.names(ds, part)
  +old = hub.held(ds, name, nv)
  +taken = taken.why(member(ds, name), hub.clash(ds, name, part), name, rename)
  Bool.pick(String, renamed.ok(rename),
    Bool.pick(String, open(all, rename), open.why(part, all),
      Bool.pick(String, String.is_empty(old), taken, held.why(nv, old, name))),
    "ez: --rename " ++ rename ++ " is not a TOML bare key " ++
      "(letters, digits, `-` and `_`)")
