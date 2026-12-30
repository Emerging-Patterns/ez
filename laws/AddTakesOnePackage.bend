# `ez add <repository>` takes one of the packages the repository holds: the
# one its own ez.toml names, or one in a directory whose ez.toml has a
# `[package] name`, as `cargo add --git` finds the crates of a repository.
#
# `--package <name>` names it, and may be given more than once: each package
# is then added in turn, and the first refusal ends the command. A name no
# package of the checkout has is refused with the names there are. With no
# `--package` it is the package in whose directory the entry file given is,
# and with neither the one at the top of the repository; a repository with no
# package there is refused with the names there are, unless the checkout has
# the entry to add. `--package` with an entry file is refused, since each
# says which package, and so is `--package` with a hub package.
#
# A package named with no ref is taken at the newest of its own tags,
# `<name>-` and a version, where the newest is the one laws/AddPinsChosenRef
# says of tags that are versions alone; one that has none is taken at the ref
# an add with no `--package` takes. In a workspace that records the
# repository already it is taken at the commit recorded
# (laws/WorkspaceOnePinPerSource.bend).
#
# The add then goes on as if that ref and the package's entry had been typed,
# so what laws say of an add with a ref and an entry holds of it. What is
# left is the name in ez.toml: a package the ledger records keeps its
# section, one it does not is named by its own `[package] name`, and a
# section that is another package's is refused, so two packages of a
# repository stand beside each other. `--rename` names it instead, and is
# refused with more than one `--package`.
#
# A repository that holds only the package at its top is added exactly as it
# was asked for.
#
# also rests on: laws/AddPinsChosenRef.bend, laws/AddEntryChosen.bend,
# laws/DependencyNameChosen.bend, laws/BareNameAddsNewest.bend
import Base
import ../src/add/package.bend as P
import ../src/add/plan.bend as AP
import ../src/add/world.bend as A
import ../src/ez/named.bend as Named
import ../src/git/git.bend as Git
import ../src/ledger/manifest.bend as M
import ../src/lock/up.bend as Up
import ../src/pkg/pkg.bend as K
import ../src/ws/workspace.bend as W

# the World a step goes on with, and the one it was given when it does not
# go on. Law vocabulary: ez never calls it.
def went(st: P.Step, world: A.World) -> A.World:
  match st:
    case P.Go{now}:
      now
    case P.Ask{_asks}:
      world
    case P.Stop{_why}:
      world

# whether a step refuses. Law vocabulary too.
def stops(st: P.Step) -> Bool:
  match st:
    case P.Go{_world}:
      False{}
    case P.Ask{_asks}:
      False{}
    case P.Stop{_why}:
      True{}

# the packages a line adds. Law vocabulary too.
def adds(wanted: P.Wanted) -> List<&2, String>:
  match wanted:
    case P.Each{names}:
      names
    case P.Refused{_why}:
      []

# a World without what the step settles: the ref, the entry and the name the
# package goes by. Law vocabulary too.
def bare(world: A.World) -> A.World:
  A.World{A.Args{target, _ref, _entry, rename, _own}, here, home, ledger, ignore, replies, hubs} = world
  A.World{A.Args{target, "", "", rename, ""}, here, home, ledger, ignore, replies, hubs}

# LAW: whatever is asked for, the add goes on with the same target,
# `--rename`, ledger and answers: only the ref, the entry and the name the
# package goes by are settled
law rest_kept:
  for +name: String
  for +w: A.World
  {bare(went(P.step(name, w), w)) == bare(w) : A.World}

# LAW: `--package` given is an add of each, in that order
law each_added:
  for +hd: String
  for +tl: List<&2, String>
  {P.wanted(hd <> tl, "") == P.Each{hd <> tl} : P.Wanted}

# LAW: and one `--rename` for several of them adds none
law one_name_one_package:
  for +hd: String
  for +nx: String
  for +tl: List<&2, String>
  for +rename: String
  for n: {String.is_empty(rename) == False{} : Bool}
  {adds(P.wanted(hd <> nx <> tl, rename)) == [] : List<&2, String>}

# LAW: with no `--package`, a repository whose checkout holds no package under
# its top is added as it was asked for
law one_package_as_given:
  for +w: A.World
  for one: {P.nested(AP.files(w)) == [] : List<&2, W.Ledger>}
  {went(P.step("", w), w) == w : A.World}

# LAW: with no `--package`, an add of a hub package goes on as it was given
law hub_as_given:
  for +w: A.World
  for h: {A.named(w) == True{} : Bool}
  {P.step("", w) == P.Go{w} : P.Step}

# LAW: and one with a `--package` is refused
law hub_package_refused:
  for +name: String
  for +w: A.World
  for h: {A.named(w) == True{} : Bool}
  for n: {String.is_empty(name) == False{} : Bool}
  {stops(P.step(name, w)) == True{} : Bool}

# LAW: a package named with no ref is looked for at the newest of its own tags
law own_tag_taken:
  for +name: String
  for +w: A.World
  for +m: M.Manifest
  for +text: String
  for h: {A.named(w) == False{} : Bool}
  for r: {A.read(w) == M.Good{m} : M.Read}
  for p: {P.placed(A.place(w)) == True{} : Bool}
  for +n: {String.is_empty(name) == False{} : Bool}
  for f: {A.ref(w) == "" : String}
  for e: {A.entry.arg(w) == "" : String}
  for rn: {A.rename(w) == "" : String}
  for t: {AP.said(w, AP.QTags{}) == Up.Said{text} : Up.Said}
  {P.step(name, w) == P.at(name, A.aimed(w, A.target(w),
    P.newest(name, Git.tag.names(Git.rows(String.lines(text)))))) : P.Step}

# LAW: the newest of a package's tags is its name, a dash, and the version
# `Git.choose` takes of what follows them
law newest_is_chosen:
  for +name: String
  for +tags: List<&2, String>
  for v: {String.is_empty(Git.choose(P.versions(tags, name ++ "-"))) == False{} : Bool}
  {P.newest(name, tags) == (name ++ "-") ++ Git.choose(P.versions(tags, name ++ "-")) : String}

# LAW: and it is one of the remote's tags
law newest_is_a_tag:
  for +name: String
  for +tags: List<&2, String>
  for +v: {String.is_empty(Git.choose(P.versions(tags, name ++ "-"))) == False{} : Bool}
  exs xs: List<&2, String>
  exs ys: List<&2, String>
  {List.append(&2, String, xs, P.newest(name, tags) <> ys) == tags : List<&2, String>}

# LAW: a package none of whose tags is a version is looked for with no ref,
# as an add with no `--package` is
law no_tag_no_ref:
  for +name: String
  for +tags: List<&2, String>
  for v: {String.is_empty(Git.choose(P.versions(tags, name ++ "-"))) == True{} : Bool}
  {P.newest(name, tags) == "" : String}

# LAW: every ez.toml of the checkout in a directory, with a `[package] name`,
# is a package `--package` finds
law nested_found:
  for +xs: List<&2, K.Source>
  for +at: String
  for +text: String
  for +ys: List<&2, K.Source>
  for +own: W.Ledger
  for +l: {W.ledger.of(at, text) == Some{own} : Maybe<&2, W.Ledger>}
  for +n: {String.is_empty(W.ledger.name(own)) == False{} : Bool}
  exs as: List<&2, W.Ledger>
  exs bs: List<&2, W.Ledger>
  {List.append(&2, W.Ledger, as, own <> bs)
    == P.nested(List.append(&2, K.Source, xs, K.Source{at, text} <> ys)) : List<&2, W.Ledger>}

# LAW: a package found is one of the name asked for
law found_is_named:
  for +ls: List<&2, W.Ledger>
  for +name: String
  for +own: W.Ledger
  for f: {P.find(ls, name) == Some{own} : Maybe<&2, W.Ledger>}
  {String.eq(W.ledger.name(own), name) == True{} : Bool}

# LAW: once the checkout is there, an add that goes on with a package named is
# walked from that package's entry
law named_entry_taken:
  for +name: String
  for +w: A.World
  for +own: W.Ledger
  for n: {String.is_empty(name) == False{} : Bool}
  for v: {AP.decide.tip(AP.tip(w), w) == AP.Go{} : AP.Verdict}
  for f: {P.find(P.all(w), name) == Some{own} : Maybe<&2, W.Ledger>}
  for +go: {stops(P.at(name, w)) == False{} : Bool}
  {A.entry.arg(went(P.at(name, w), w)) == P.entry(w, own) : String}

# LAW: a name no package of the checkout has is refused, with the names there
# are
law unknown_refused:
  for +name: String
  for +w: A.World
  for n: {String.is_empty(name) == False{} : Bool}
  for v: {AP.decide.tip(AP.tip(w), w) == AP.Go{} : AP.Verdict}
  for f: {P.find(P.all(w), name) == None{} : Maybe<&2, W.Ledger>}
  {P.at(name, w) == P.Stop{P.none.why(w, name)} : P.Step}

# LAW: with no `--package` and no entry, a repository that has neither a
# package at its top nor the entry to add is refused
law no_top_refused:
  for +w: A.World
  for v: {AP.decide.tip(AP.tip(w), w) == AP.Go{} : AP.Verdict}
  for s: {List.is_empty(&2, W.Ledger, P.nested(AP.files(w))) == False{} : Bool}
  for e: {A.entry.arg(w) == "" : String}
  for p: {P.topped(w) == False{} : Bool}
  {stops(P.at("", w)) == True{} : Bool}

# LAW: a package goes on under a name whose section in ez.toml, when there is
# one, is its own, so an add never replaces another package of the repository
# or another source
law others_kept:
  for +entry: String
  for +own: W.Ledger
  for +w: A.World
  for o: {A.own(w) == "" : String}
  {P.free(w, own, M.find(A.deps(w), A.own(went(P.go(entry, own, w), w)))) == True{} : Bool}

# LAW: a package under the repository's top that the ledger records keeps the
# section it has
law section_kept:
  for +entry: String
  for +hd: String
  for +tl: List<&2, String>
  for +pkg: String
  for +ww: Bool
  for +nn: String
  for +w: A.World
  for rn: {A.rename(w) == "" : String}
  for m: {P.mine(A.deps(w), w, W.Ledger{hd <> tl, pkg, ww}) == [nn] : List<&2, String>}
  for f: {P.free(w, W.Ledger{hd <> tl, pkg, ww}, M.find(A.deps(w), nn)) == True{} : Bool}
  {P.go(entry, W.Ledger{hd <> tl, pkg, ww}, w) == P.Go{A.settled(w, entry, nn)} : P.Step}

# LAW: one it does not record goes by its own name, when that is a TOML bare
# key and no other source has it
law own_name_taken:
  for +entry: String
  for +hd: String
  for +tl: List<&2, String>
  for +pkg: String
  for +ww: Bool
  for +w: A.World
  for rn: {A.rename(w) == "" : String}
  for m: {P.mine(A.deps(w), w, W.Ledger{hd <> tl, pkg, ww}) == [] : List<&2, String>}
  for b: {Named.bare(pkg) == True{} : Bool}
  for f: {P.free(w, W.Ledger{hd <> tl, pkg, ww}, M.find(A.deps(w), pkg)) == True{} : Bool}
  {P.go(entry, W.Ledger{hd <> tl, pkg, ww}, w) == P.Go{A.settled(w, entry, pkg)} : P.Step}
