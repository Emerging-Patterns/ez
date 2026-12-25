# ez.toml is read with the pins of its lock. A dependency's section with no
# `hash`, or a tool's git section with no `rev` or no `narHash`, is an ask,
# and it reads with the lock's record of the same name when that record holds
# a pin and answers it: the same `hub` name, or the same repo and the same
# `tag`, or, for an ask with no tag, a record with none. Whatever else the
# ask gives, a `rev`, a `root`, a `narHash` or a dependency's `entry`, the
# record has to agree with. A record that does not answer the ask is not
# used, so a pin is never read for another version, tag, commit, repo or
# entry than the one ez.toml asks for, and editing one section opens that ask
# and no other.
#
# What the record fills is the hash, the commit, the root (`.` when it holds
# none), the NAR hash and a dependency's entry. The name, the repo as ez.toml
# writes it, the tag, the hub name and `vendor` stay ez.toml's, and so do a
# tool's entry and binary.
#
# A repo's path is compared from the lock's directory. In a workspace the lock
# is the root's, and a member's ez.toml is in a directory `dir` under it
# (laws/RootLockAnswersMembers.bend).
#
# also rests on: laws/OldLedgerReadsAlone.bend for a section that holds its
# own pin.
import Base
import ../src/ledger/manifest.bend as M
import ../src/lock/lock.bend as L
import ../src/lock/book.bend as Book

# LAW: every dependency reads with the lock's record of its own name
law each_by_name:
  for +dir: String
  for +hd: M.Dep
  for +tl: List<&2, M.Dep>
  for +recs: List<&2, M.Dep>
  {Book.deps.fill(dir, hd <> tl, recs)
    == Book.dep.fill(dir, hd, M.find(recs, M.dep.name(hd))) <> Book.deps.fill(dir, tl, recs)
    : List<&2, M.Dep>}

# LAW: a git ask that its record answers reads with what the record resolved
law git_filled:
  for +dir: String
  for +name: String
  for +entry: String
  for +url: String
  for +rev: String
  for +tag: String
  for +root: String
  for +nar: String
  for +vend: Bool
  for +rn: String
  for +rh: String
  for +re: String
  for +rurl: String
  for +rrev: String
  for +rtag: String
  for +rroot: String
  for +rnar: String
  for +rvend: Bool
  for yes: {Book.dep.answers(dir, M.Dep{name, "", entry, M.Git{url, rev, tag, root, nar, vend}},
    M.Dep{rn, rh, re, M.Git{rurl, rrev, rtag, rroot, rnar, rvend}}) == True{} : Bool}
  {Book.dep.fill(dir, M.Dep{name, "", entry, M.Git{url, rev, tag, root, nar, vend}},
    M.Dep{rn, rh, re, M.Git{rurl, rrev, rtag, rroot, rnar, rvend}})
    == M.Dep{name, rh, re, M.Git{url, rrev, tag, M.root.or(rroot), rnar, vend}} : M.Dep}

# LAW: and a hub ask, with the hash and the entry its record holds
law hub_filled:
  for +dir: String
  for +name: String
  for +entry: String
  for +nv: String
  for +rn: String
  for +rh: String
  for +re: String
  for +rnv: String
  for yes: {Book.dep.answers(dir, M.Dep{name, "", entry, M.Hub{nv}}, M.Dep{rn, rh, re, M.Hub{rnv}}) == True{} : Bool}
  {Book.dep.fill(dir, M.Dep{name, "", entry, M.Hub{nv}}, M.Dep{rn, rh, re, M.Hub{rnv}})
    == M.Dep{name, rh, re, M.Hub{nv}}
    : M.Dep}

# LAW: an ask its record does not answer reads as it is
law unanswered_open:
  for +dir: String
  for +asked: M.Dep
  for +rec: M.Dep
  for no: {Book.dep.answers(dir, asked, rec) == False{} : Bool}
  {Book.dep.fill(dir, asked, rec) == asked : M.Dep}

# LAW: a tool ask that its record answers reads with the record's commit,
# root and NAR hash, and its own entry and binary
law tool_filled:
  for +dir: String
  for +name: String
  for +entry: String
  for +bin: String
  for +url: String
  for +rev: String
  for +tag: String
  for +root: String
  for +nar: String
  for +vend: Bool
  for +rn: String
  for +re: String
  for +rb: String
  for +rurl: String
  for +rrev: String
  for +rtag: String
  for +rroot: String
  for +rnar: String
  for +rvend: Bool
  for yes: {Book.tool.reads(dir, M.Git{url, rev, tag, root, nar, vend}, M.Git{rurl, rrev, rtag, rroot, rnar, rvend})
    == True{} : Bool}
  {Book.tool.fill(dir, M.Cli{name, entry, bin, M.Git{url, rev, tag, root, nar, vend}},
    M.Cli{rn, re, rb, M.Git{rurl, rrev, rtag, rroot, rnar, rvend}})
    == M.Cli{name, entry, bin, M.Git{url, rrev, tag, M.root.or(rroot), rnar, vend}} : M.Cli}

# LAW: a record with no hash answers nothing
law hashless_no_answer:
  for +dir: String
  for +asked: M.Dep
  for +rn: String
  for +re: String
  for +rsrc: M.Source
  {Book.dep.answers(dir, asked, M.Dep{rn, "", re, rsrc}) == False{} : Bool}

# LAW: a hub record of another name or version does not answer an ask
law other_name_no_answer:
  for +dir: String
  for +nv: String
  for +rnv: String
  for ne: {String.eq(nv, rnv) == False{} : Bool}
  {Book.source.answers(dir, M.Hub{nv}, M.Hub{rnv}) == False{} : Bool}

# LAW: nor does a git record of another repo
law other_repo_no_answer:
  for +dir: String
  for +url: String
  for +rev: String
  for +tag: String
  for +root: String
  for +nar: String
  for +vend: Bool
  for +rurl: String
  for +rrev: String
  for +rtag: String
  for +rroot: String
  for +rnar: String
  for +rvend: Bool
  for ne: {Book.same.url(dir, url, rurl) == False{} : Bool}
  {Book.source.answers(dir, M.Git{url, rev, tag, root, nar, vend}, M.Git{rurl, rrev, rtag, rroot, rnar, rvend})
    == False{}
    : Bool}

# LAW: nor one of another tag, or of a tag when the ask names none
law other_tag_no_answer:
  for +dir: String
  for +url: String
  for +rev: String
  for +tag: String
  for +root: String
  for +nar: String
  for +vend: Bool
  for +rurl: String
  for +rrev: String
  for +rtag: String
  for +rroot: String
  for +rnar: String
  for +rvend: Bool
  for ne: {String.eq(tag, rtag) == False{} : Bool}
  {Book.source.answers(dir, M.Git{url, rev, tag, root, nar, vend}, M.Git{rurl, rrev, rtag, rroot, rnar, rvend})
    == False{}
    : Bool}

# LAW: nor one of another commit, when the ask names one
law other_commit_no_answer:
  for +dir: String
  for +url: String
  for +rev: String
  for +tag: String
  for +root: String
  for +nar: String
  for +vend: Bool
  for +rurl: String
  for +rrev: String
  for +rtag: String
  for +rroot: String
  for +rnar: String
  for +rvend: Bool
  for given: {String.is_empty(rev) == False{} : Bool}
  for ne: {String.eq(rev, rrev) == False{} : Bool}
  {Book.source.answers(dir, M.Git{url, rev, tag, root, nar, vend}, M.Git{rurl, rrev, rtag, rroot, rnar, rvend})
    == False{}
    : Bool}

# LAW: nor one of another entry, when the ask names one
law other_entry_no_answer:
  for +dir: String
  for +name: String
  for +hash: String
  for +entry: String
  for +src: M.Source
  for +rn: String
  for +rh: String
  for +re: String
  for +rsrc: M.Source
  for given: {String.is_empty(entry) == False{} : Bool}
  for ne: {String.eq(entry, re) == False{} : Bool}
  {Book.dep.answers(dir, M.Dep{name, hash, entry, src}, M.Dep{rn, rh, re, rsrc}) == False{} : Bool}
