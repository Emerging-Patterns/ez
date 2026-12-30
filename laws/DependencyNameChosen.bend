# A dependency's ledger name is `--rename` when given, which must be a TOML
# bare key; otherwise the name the ledger already records for that source;
# otherwise the target's `[package] name` when it is a TOML bare key;
# otherwise the repository's name; otherwise the directory's name. A package
# of a repository that holds several is settled first, with the name it goes
# by (laws/AddTakesOnePackage.bend). A hub package added by its
# `<name>@<version>` is named by `--rename` when given; otherwise by the name
# the ledger already records for a dependency added by the same name part, so
# another version replaces it; otherwise by the name part. A name the ledger
# gives a different source is refused, unless
# `--rename` asks for that very name: then the add takes that one's place, a
# commit a hub version's and a hub version a commit's among them. An entry for
# a workspace member keeps its name, whatever `--rename` says.
#
# A ledger may record a package at several versions, each under its own name.
# `--rename` with a name the ledger does not have adds a version beside those
# it records, which stay as they are, and moves no import line
# (laws/AddMovesImports.bend); with the name of one of them it replaces that
# one. An add with no `--rename` of a package the ledger records more than
# once is refused, since it does not say which to replace. One version is
# recorded under one name: a second name for the same `<name>@<version>`, or
# for the same commit and entry file of a git source, is refused.
import Base
import ../src/ledger/manifest.bend as M
import ../src/add/world.bend as A
import ../src/add/plan.bend as AP
import ../src/add/hub.bend as H
import ../src/ez/named.bend as Named

# LAW: the dependency is recorded under the name `Named.as` gives, over the
# ledger, the source, `--rename` or the name its package goes by, and the
# checkout's own `[package] name`
law add_records_named:
  for +w: A.World
  for ok: {AP.refuses(w) == False{} : Bool}
  {M.dep.name(AP.added(w))
    == Named.as(A.deps(w), A.url(w), A.key(w), AP.pkg(w), A.fresh(w)) : String}

# LAW: and whenever `Named.why.as` objects to that name, `ez add` refuses
law add_refuses_named:
  for +w: A.World
  for why: {False{} == String.is_empty(Named.why.as(A.deps(w), AP.name(w), A.url(w),
    AP.rev(w), AP.entry(w), A.key(w))) : Bool}
  {AP.refuses(w) == True{} : Bool}

# LAW: the key is `--rename` when given, else the key the ledger gives a
# dependency added by the same name part, else the name part itself
law add_named_key:
  for +w: A.World
  {M.dep.name(H.added(w))
    == Named.hub.key(A.deps(w), Named.hub.part(A.target(w)), A.rename(w)) : String}

# LAW: and whenever `Named.hub.why` objects to it, the add refuses: a
# `--rename` that is no key, an add that leaves open which version it
# replaces, a version the ledger records under another key, or a key that is
# not the add's to take
law add_named_refuses_clash:
  for +w: A.World
  for why: {False{} == String.is_empty(Named.hub.why(A.deps(w), H.key(w), A.target(w),
    A.rename(w))) : Bool}
  {H.refuses(w) == True{} : Bool}

# named: what `ez add` records a dependency under. Its source names it, never
# its entry file; the ledger keeps the name it already gave that source, and
# refuses to hand a name it gave one source to another.

# LAW: a source is named by what follows its last slash, whatever comes
# before. A slug, a url and a resolved directory are all named this way, so
# two packages whose entry is `main.bend` are named after their repositories.
law leaf_is_last:
  for p: String
  for +n: String
  for e: {Named.Seen{False{}, n} == Named.last(n) : Named.Seen}
  {Named.leaf(p ++ ("/" ++ n)) == n : String}

# LAW: a package whose own `[package] name` is a TOML bare key is named by it
law own_package:
  for +pkg: String
  for +fresh: String
  for e: {True{} == Named.bare(pkg) : Bool}
  {Named.own(pkg, fresh) == pkg : String}

# LAW: a package name that is not a bare key, or none at all, falls through to
# the name the source gives itself rather than being refused
law own_invalid:
  for +pkg: String
  for +fresh: String
  for e: {False{} == Named.bare(pkg) : Bool}
  {Named.own(pkg, fresh) == fresh : String}

# LAW: the name the ledger already gives this source beats the package's own
# name and the source's
law name_keeps:
  for n: String
  for h: String
  for en: String
  for +url: String
  for rev: String
  for tag: String
  for root: String
  for nar: String
  for vend: Bool
  for t: List<&2, M.Dep>
  for +pkg: String
  for +fresh: String
  {Named.name(M.Dep{n, h, en, M.Git{url, rev, tag, root, nar, vend}} <> t, url,
    pkg, fresh) == n : String}

# LAW: `--rename`, when given, is the name, ahead of the ledger's, the
# package's and the source's
law rename_wins:
  for ds: List<&2, M.Dep>
  for +url: String
  for +rename: String
  for +pkg: String
  for +fresh: String
  for e: {False{} == String.is_empty(rename) : Bool}
  {Named.as(ds, url, rename, pkg, fresh) == rename : String}

# LAW: a `--rename` that is not a bare key, like `a.b`, is refused
law rename_dotted:
  for +a: String
  for +b: String
  {Named.renamed.ok(a ++ ("." ++ b)) == False{} : Bool}

# LAW: every entry of a git source is one of the names the ledger records it
# under
law names_hold_source:
  for n: String
  for h: String
  for en: String
  for +url: String
  for rev: String
  for tag: String
  for root: String
  for nar: String
  for vend: Bool
  for t: List<&2, M.Dep>
  {Named.names(M.Dep{n, h, en, M.Git{url, rev, tag, root, nar, vend}} <> t, url)
    == n <> Named.names(t, url) : List<&2, String>}

# LAW: and an entry of any other source is not
law names_skip_other:
  for n: String
  for h: String
  for en: String
  for +s: M.Source
  for +url: String
  for t: List<&2, M.Dep>
  for ne: {False{} == Named.from(s, url) : Bool}
  {Named.names(M.Dep{n, h, en, s} <> t, url) == Named.names(t, url) : List<&2, String>}

# LAW: an add with no `--rename` of a source the ledger records under more
# than one name is refused
law open_refused:
  for +ds: List<&2, M.Dep>
  for +name: String
  for +url: String
  for +rev: String
  for +entry: String
  for several: {True{} == Named.many(Named.names(ds, url)) : Bool}
  {False{} == String.is_empty(Named.why.as(ds, name, url, rev, entry, "")) : Bool}

# LAW: a commit the ledger records under another name, from the same entry
# file, is refused, whatever `--rename` says
law same_commit_refused:
  for +n: String
  for +h: String
  for +en: String
  for +url: String
  for +rev: String
  for +tag: String
  for +root: String
  for +nar: String
  for +vend: Bool
  for +t: List<&2, M.Dep>
  for +name: String
  for +rename: String
  for +full: {False{} == String.is_empty(n) : Bool}
  for +at: {False{} == String.is_empty(rev) : Bool}
  for +ne: {False{} == String.eq(n, name) : Bool}
  {False{} == String.is_empty(Named.why.as(M.Dep{n, h, en, M.Git{url, rev, tag, root, nar, vend}} <> t,
    name, url, rev, en, rename)) : Bool}

# LAW: any other commit is not refused under a `--rename` that is a bare key,
# however many the ledger records and whatever source has that name, unless it
# is a workspace member's
law rename_takes_another_commit:
  for +ds: List<&2, M.Dep>
  for +rename: String
  for +url: String
  for +rev: String
  for +entry: String
  for +key: {True{} == Named.bare(rename) : Bool}
  for other: {"" == Named.held(ds, rename, url, rev, entry) : String}
  for free: {False{} == Named.member(ds, rename) : Bool}
  {Named.why.as(ds, rename, url, rev, entry, rename) == "" : String}

# LAW: a name the ledger gives another source is refused when `--rename` does
# not ask for it
law other_source_refused:
  for +ds: List<&2, M.Dep>
  for +name: String
  for +url: String
  for +rev: String
  for +entry: String
  for clash: {True{} == Named.clash(ds, name, url) : Bool}
  {False{} == String.is_empty(Named.why.as(ds, name, url, rev, entry, "")) : Bool}

# LAW: and one it gives a workspace member is refused, whatever `--rename` says
law member_refused:
  for +ds: List<&2, M.Dep>
  for +name: String
  for +url: String
  for +rev: String
  for +entry: String
  for +rename: String
  for held: {True{} == Named.member(ds, name) : Bool}
  {False{} == String.is_empty(Named.why.as(ds, name, url, rev, entry, rename)) : Bool}

# LAW: the name held by this same git source is not a clash: that is a re-add
law clash_same:
  for +n: String
  for h: String
  for en: String
  for +url: String
  for rev: String
  for tag: String
  for root: String
  for nar: String
  for vend: Bool
  for t: List<&2, M.Dep>
  {Named.clash(M.Dep{n, h, en, M.Git{url, rev, tag, root, nar, vend}} <> t, n,
    url) == False{} : Bool}

# LAW: the name held by another git source is a clash
law clash_other:
  for +n: String
  for h: String
  for en: String
  for u: String
  for +url: String
  for rev: String
  for tag: String
  for root: String
  for nar: String
  for vend: Bool
  for t: List<&2, M.Dep>
  for ne: {False{} == String.eq(u, url) : Bool}
  {Named.clash(M.Dep{n, h, en, M.Git{u, rev, tag, root, nar, vend}} <> t, n,
    url) == True{} : Bool}

# LAW: and so is the name held by a hub dependency
law clash_hub:
  for +n: String
  for h: String
  for en: String
  for +url: String
  for t: List<&2, M.Dep>
  {Named.clash(M.Dep{n, h, en, M.Hub{""}} <> t, n, url) == True{} : Bool}

# LAW: a hub package is recorded under `--rename` when it is given
law hub_rename_wins:
  for ds: List<&2, M.Dep>
  for +part: String
  for +rename: String
  for e: {False{} == String.is_empty(rename) : Bool}
  {Named.hub.key(ds, part, rename) == rename : String}

# LAW: else under the key the ledger gives a dependency added by the same
# name part, so another version replaces it, as a git dependency added again
# at a new tag does
law hub_key_keeps:
  for +n: String
  for h: String
  for en: String
  for +nv: String
  for t: List<&2, M.Dep>
  for e: {False{} == String.is_empty(n) : Bool}
  {Named.hub.key(M.Dep{n, h, en, M.Hub{nv}} <> t, Named.hub.part(nv), "") == n : String}

# LAW: else under the name part itself
law hub_key_fresh:
  for +part: String
  {Named.hub.key([], part, "") == part : String}

# LAW: a key the ledger gives a git dependency clashes
law hub_clash_git:
  for +k: String
  for h: String
  for en: String
  for url: String
  for rev: String
  for tag: String
  for root: String
  for nar: String
  for vend: Bool
  for t: List<&2, M.Dep>
  for +part: String
  {Named.hub.clash(M.Dep{k, h, en, M.Git{url, rev, tag, root, nar, vend}} <> t, k, part)
    == True{} : Bool}

# LAW: every entry of a hub package's name part is one of the names the ledger
# records it under
law hub_names_hold_part:
  for n: String
  for h: String
  for en: String
  for +nv: String
  for t: List<&2, M.Dep>
  {Named.hub.names(M.Dep{n, h, en, M.Hub{nv}} <> t, Named.hub.part(nv))
    == n <> Named.hub.names(t, Named.hub.part(nv)) : List<&2, String>}

# LAW: and an entry of any other source is not
law hub_names_skip_other:
  for n: String
  for h: String
  for en: String
  for +s: M.Source
  for +part: String
  for t: List<&2, M.Dep>
  for ne: {False{} == Named.hub.from(s, part) : Bool}
  {Named.hub.names(M.Dep{n, h, en, s} <> t, part) == Named.hub.names(t, part) : List<&2, String>}

# LAW: an add with no `--rename` of a hub package the ledger records under
# more than one name is refused
law hub_open_refused:
  for +ds: List<&2, M.Dep>
  for +name: String
  for +nv: String
  for several: {True{} == Named.many(Named.hub.names(ds, Named.hub.part(nv))) : Bool}
  {False{} == String.is_empty(Named.hub.why(ds, name, nv, "")) : Bool}

# LAW: a version the ledger records under another name is refused, whatever
# `--rename` says
law same_version_refused:
  for +n: String
  for +h: String
  for +en: String
  for +nv: String
  for +t: List<&2, M.Dep>
  for +name: String
  for +rename: String
  for +full: {False{} == String.is_empty(n) : Bool}
  for +ne: {False{} == String.eq(n, name) : Bool}
  {False{} == String.is_empty(Named.hub.why(M.Dep{n, h, en, M.Hub{nv}} <> t, name, nv, rename)) : Bool}

# LAW: any other version is not refused under a `--rename` that is a bare key,
# however many the ledger records and whatever source has that name, unless it
# is a workspace member's
law rename_takes_another_version:
  for +ds: List<&2, M.Dep>
  for +rename: String
  for +nv: String
  for +key: {True{} == Named.bare(rename) : Bool}
  for other: {"" == Named.hub.held(ds, rename, nv) : String}
  for free: {False{} == Named.member(ds, rename) : Bool}
  {Named.hub.why(ds, rename, nv, rename) == "" : String}

# LAW: a key the ledger gives another source is refused when `--rename` does
# not ask for it
law hub_other_source_refused:
  for +ds: List<&2, M.Dep>
  for +name: String
  for +nv: String
  for clash: {True{} == Named.hub.clash(ds, name, Named.hub.part(nv)) : Bool}
  {False{} == String.is_empty(Named.hub.why(ds, name, nv, "")) : Bool}

# LAW: and one it gives a workspace member is refused, whatever `--rename` says
law hub_member_refused:
  for +ds: List<&2, M.Dep>
  for +name: String
  for +nv: String
  for +rename: String
  for held: {True{} == Named.member(ds, name) : Bool}
  {False{} == String.is_empty(Named.hub.why(ds, name, nv, rename)) : Bool}
