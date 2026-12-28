# `ez tree` shows a project's dependencies whole. Every package the tree
# starts from has a row of its own at the left: the dependencies ez.toml
# names, and, in the tree under `[tools]`, the tools it pins. Under a package
# there is a row for every package its `.bend` files import, by hash or by a
# name the lock resolves, and no row for any other. A package that comes up
# again has its imports under its first row only, and the later row says so.
#
# What a package imports is read from every `.bend` file the lock names in
# it, with the reader `ez lock` walks by (`L.kids.in`,
# laws/LockHoldsEveryImport.bend), and listed once each, in order of what the
# packages are called. A tree that lacks one of those files is not shown
# (laws/TreeRefusedInPart.bend).
#
# A row is a line of its own (`line`, src/tree/plan.bend). How it is drawn,
# and what a package is called, is wording and no guarantee.
import Base
import ../src/toml/toml.bend as T
import ../src/lock/lock.bend as L
import ../src/pkg/pkg.bend as K
import ../src/tree/world.bend as TW
import ../src/tree/walk.bend as Walk
import ../src/tree/plan.bend as TP

# whether a tree has a row for a package. Law vocabulary.
def shown(rs: List<&2, Walk.Row>, +hash: String) -> Bool:
  L.seen.holds(Walk.hashes(rs), hash)

# whether a tree has a row for a package under another, or, under "", for one
# it starts from. Law vocabulary.
def under(rs: List<&2, Walk.Row>, +up: String, +hash: String) -> Bool:
  match rs:
    case []:
      False{}
    case Walk.Row{_lead, +over, +mine, _again} <> t:
      +rest = under(t, up, hash)
      Bool.or(Bool.and(String.eq(over, up), String.eq(mine, hash)), rest)

# whether a package's files hold one at this path. Law vocabulary.
def has.file(fs: List<&2, K.Item>, +at: String) -> Bool:
  match fs:
    case []:
      False{}
    case +h <> t:
      +rest = has.file(t, at)
      Bool.or(String.eq(K.file.at(h), at), rest)

# whether a lock's packages name this file of this package. Law vocabulary.
def names.file(ps: List<&2, L.Pack>, +hash: String, +at: String) -> Bool:
  match ps:
    case []:
      False{}
    case L.Pack{+h, _src, fs} <> t:
      +rest = names.file(t, hash, at)
      Bool.or(Bool.and(String.eq(h, hash), has.file(fs, at)), rest)

# whether a file is among those asked for. Law vocabulary.
def asked(qs: List<&2, TW.Ask>, +hash: String, +at: String) -> Bool:
  match qs:
    case []:
      False{}
    case TW.Ask{+h, +a} <> t:
      +rest = asked(t, hash, at)
      Bool.or(Bool.and(String.eq(h, hash), String.eq(a, at)), rest)

# LAW: every package a tree starts from has a row at the left
law tree_shows_starts:
  for +starts: List<&2, String>
  for +gs: List<&2, Walk.Node>
  for +hash: String
  for start: {L.seen.holds(starts, hash) == True{} : Bool}
  {under(Walk.rows(starts, gs), "", hash) == True{} : Bool}

# LAW: a package with a row has one under it for every package it imports
law tree_shows_imports:
  for +starts: List<&2, String>
  for +gs: List<&2, Walk.Node>
  for +pack: String
  for in_tree: {shown(Walk.rows(starts, gs), pack) == True{} : Bool}
  for +hash: String
  for imports: {L.seen.holds(Walk.kids.of(gs, pack), hash) == True{} : Bool}
  {under(Walk.rows(starts, gs), pack, hash) == True{} : Bool}

# LAW: and no other row: one at the left is a package the tree starts from,
# and one under a package is a package that one imports
law tree_shows_nothing_else:
  for +starts: List<&2, String>
  for +gs: List<&2, Walk.Node>
  for +up: String
  for +hash: String
  for row: {under(Walk.rows(starts, gs), up, hash) == True{} : Bool}
  {Bool.or(Bool.and(String.eq("", up), L.seen.holds(starts, hash)),
    L.seen.holds(Walk.kids.of(gs, up), hash)) == True{} : Bool}

# LAW: the packages the tree has a locked package import are those its files
# import, whatever they are called
law tree_reads_imports:
  for +ls: List<&2, L.Name>
  for +ns: List<&2, L.Name>
  for +files: List<&2, TW.Seen>
  for +hs: List<&2, String>
  for +pack: String
  for locked: {L.seen.holds(hs, pack) == True{} : Bool}
  for +hash: String
  {L.seen.holds(Walk.kids.of(TP.graph(ls, ns, files, hs), pack), hash)
    == L.seen.holds(L.kids.in(ns, TP.texts(files, pack)), hash) : Bool}

# LAW: putting packages in order, each once, loses none and adds none, so the
# tree starts from the dependencies ez.toml names and the tools it pins
law tree_order_keeps:
  for +ls: List<&2, L.Name>
  for +ks: List<&2, String>
  for +hash: String
  {L.seen.holds(TP.tidy(ls, ks), hash) == L.seen.holds(ks, hash) : Bool}

# LAW: every `.bend` file the lock names in a package is read
law tree_reads_every_file:
  for +lock: String
  for +hash: String
  for +at: String
  for +bend: {String.ends_with(at, ".bend") == True{} : Bool}
  for named: {names.file(L.packs(T.sects(T.parse(lock))), hash, at) == True{} : Bool}
  {asked(TP.asks(lock), hash, at) == True{} : Bool}
