# tree/walk: the packages a list of packages reaches, laid out as a tree.
# A package is a string, its `0x` hash, and `Node` says which packages it
# imports. `rows` is the tree, one row to a line: each package, and under it
# the ones it imports. A package's imports are laid out the first time it
# comes up, and a later row of it says that they are above, as `cargo tree`
# does, so a package that many others share costs one row each time and its
# own tree once.
import Base
import ../lock/lock.bend as L

# a package and the packages it imports
type Node is Data:
  Node{hash: String, kids: List<&2, String>}

# a row still to be laid out: the drawing ahead of the package, the drawing
# ahead of the rows under it, the package it is under, "" for none, and the
# package
type Item is Data:
  Item{lead: String, stem: String, up: String, hash: String}

# a row: the drawing ahead of the package, the package it is under, "" for
# none, the package, and whether the packages it imports are above, under an
# earlier row of it
type Row is Data:
  Row{lead: String, up: String, hash: String, again: Bool}

# a package's imports when the node is its, otherwise the rest's
def kids.at(hit: Bool, kids: List<&2, String>, rest: List<&2, String>) -> List<&2, String>:
  match hit:
    case True{}:
      kids
    case False{}:
      rest

# the packages a package imports, none for one no node is about
def kids.of(gs: List<&2, Node>, +hash: String) -> List<&2, String>:
  match gs:
    case []:
      []
    case Node{+h, ks} <> t:
      kids.at(String.eq(h, hash), ks, kids.of(t, hash))

# the packages to lay out under a row: none when they are above already
def fresh(seen: Bool, kids: List<&2, String>) -> List<&2, String>:
  match seen:
    case True{}:
      []
    case False{}:
      kids

# a package under another, drawn as the last of its siblings or as one with
# more after it
def item(last: Bool, +stem: String, +up: String, +hash: String) -> Item:
  match last:
    case True{}:
      Item{stem ++ "└── ", stem ++ "    ", up, hash}
    case False{}:
      Item{stem ++ "├── ", stem ++ "│   ", up, hash}

# the packages under another, as rows to lay out
def items(+up: String, +stem: String, ks: List<&2, String>) -> List<&2, Item>:
  match ks:
    case []:
      []
    case +h <> +t:
      item(List.is_empty(&2, String, t), stem, up, h) <> items(up, stem, t)

# every row, the next first. `seen` are the packages that have had a row, and
# the imports of a package that has not are laid out ahead of what is left.
def walk(fuel: Nat, todo: List<&2, Item>, +seen: List<&2, String>, +gs: List<&2, Node>) -> List<&2, Row>:
  match fuel todo:
    case 0n _:
      []
    case 1n+_f Nil{}:
      []
    case 1n+f Con{Item{lead, +stem, up, +hash}, t}:
      +met = L.seen.holds(seen, hash)
      +ks = kids.of(gs, hash)
      Row{lead, up, hash, Bool.and(met, Bool.not(List.is_empty(&2, String, ks)))} <>
        walk(f, List.append(&2, Item, items(hash, stem, fresh(met, ks)), t), hash <> seen, gs)

# how many imports the nodes hold between them
def imports(gs: List<&2, Node>) -> Nat:
  match gs:
    case []:
      0n
    case Node{_h, ks} <> t:
      Nat.add(List.length(&2, String, ks), imports(t))

# the tree under these packages. A row is one of the packages it starts from
# or an import of a package laid out once, so there are never more rows than
# the fuel (laws/TreeShowsEveryImport.bend).
def rows(+roots: List<&2, String>, +gs: List<&2, Node>) -> List<&2, Row>:
  walk(Nat.add(List.length(&2, String, roots), imports(gs)), items("", "", roots), [], gs)

# the package of every row
def hashes(rs: List<&2, Row>) -> List<&2, String>:
  match rs:
    case []:
      []
    case Row{_lead, _up, hash, _again} <> t:
      hash <> hashes(t)
