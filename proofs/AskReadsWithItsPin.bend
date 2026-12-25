# proofs of laws/AskReadsWithItsPin.bend
import Base
import ../src/check/str.bend as Str
import ../src/ledger/manifest.bend as M
import ../src/lock/book.bend as Book
import ../laws/AskReadsWithItsPin.bend as Laws

def Laws.each_by_name(_dir, _hd, _tl, _recs):
  {==}

def Laws.git_filled(
  dir,
  name,
  entry,
  url,
  rev,
  tag,
  root,
  nar,
  vend,
  rn,
  rh,
  re,
  rurl,
  rrev,
  rtag,
  rroot,
  rnar,
  rvend,
  yes
):
  +asked : M.Dep = M.Dep{name, "", entry, M.Git{url, rev, tag, root, nar, vend}}
  +rec : M.Dep = M.Dep{rn, rh, re, M.Git{rurl, rrev, rtag, rroot, rnar, rvend}}
  %Equal.sym(Bool, Book.dep.answers(dir, asked, rec), True{}, yes)
    : {Book.dep.pick(_, asked, rec) == M.Dep{name, rh, re, M.Git{url, rrev, tag, M.root.or(rroot), rnar, vend}} : M.Dep}
  {==}

def Laws.hub_filled(dir, name, entry, nv, rn, rh, re, rnv, yes):
  +asked : M.Dep = M.Dep{name, "", entry, M.Hub{nv}}
  +rec : M.Dep = M.Dep{rn, rh, re, M.Hub{rnv}}
  %Equal.sym(Bool, Book.dep.answers(dir, asked, rec), True{}, yes)
    : {Book.dep.pick(_, asked, rec) == M.Dep{name, rh, re, M.Hub{nv}} : M.Dep}
  {==}

def Laws.unanswered_open(dir, asked, rec, no):
  %Equal.sym(Bool, Book.dep.answers(dir, asked, rec), False{}, no)
    : {Book.dep.pick(Bool.and(Bool.not(Book.dep.whole(asked)), _), asked, rec) == asked : M.Dep}
  %Equal.sym(Bool, Bool.and(Bool.not(Book.dep.whole(asked)), False{}), False{},
    Str.and_false(Bool.not(Book.dep.whole(asked))))
    : {Book.dep.pick(_, asked, rec) == asked : M.Dep}
  {==}

def Laws.tool_filled(
  dir,
  name,
  entry,
  bin,
  url,
  rev,
  tag,
  root,
  nar,
  vend,
  _rn,
  _re,
  _rb,
  rurl,
  rrev,
  rtag,
  rroot,
  rnar,
  rvend,
  yes
):
  +asrc : M.Source = M.Git{url, rev, tag, root, nar, vend}
  +rsrc : M.Source = M.Git{rurl, rrev, rtag, rroot, rnar, rvend}
  %Equal.sym(Bool, Book.tool.reads(dir, asrc, rsrc), True{}, yes)
    : {M.Cli{name, entry, bin, Book.tool.pick(_, asrc, rsrc)}
      == M.Cli{name, entry, bin, M.Git{url, rrev, tag, M.root.or(rroot), rnar, vend}} : M.Cli}
  {==}

def Laws.hashless_no_answer(_dir, asked, _rn, _re, _rsrc):
  match asked:
    case M.Dep{_an, _ah, _ae, _asrc}:
      {==}

def Laws.other_name_no_answer(_dir, nv, rnv, ne):
  %Equal.sym(Bool, String.eq(nv, rnv), False{}, ne) : {Bool.and(Bool.not(String.is_empty(nv)), _) == False{} : Bool}
  Str.and_false(Bool.not(String.is_empty(nv)))

# LAW: a repo that is compared before something that fails answers nothing
law repo_and_false:
  for +dir: String
  for +url: String
  for +rurl: String
  {Bool.and(Bool.not(String.is_empty(url)), Bool.and(Book.same.url(dir, url, rurl), False{})) == False{} : Bool}

def repo_and_false(dir, url, rurl):
  %Equal.sym(Bool, Bool.and(Book.same.url(dir, url, rurl), False{}), False{},
      Str.and_false(Book.same.url(dir, url, rurl)))
    : {Bool.and(Bool.not(String.is_empty(url)), _) == False{} : Bool}
  Str.and_false(Bool.not(String.is_empty(url)))

def Laws.other_repo_no_answer(dir, url, rev, tag, root, nar, _vend, rurl, rrev, rtag, rroot, rnar, _rvend, ne):
  %Equal.sym(Bool, Book.same.url(dir, url, rurl), False{}, ne)
    : {Bool.and(Bool.not(String.is_empty(url)), Bool.and(_, Bool.and(String.eq(tag, rtag),
        Bool.and(Book.same.if(rev, rrev), Bool.and(Book.same.root(root, rroot), Book.same.if(nar, rnar))))))
      == False{} : Bool}
  Str.and_false(Bool.not(String.is_empty(url)))

def Laws.other_tag_no_answer(dir, url, rev, tag, root, nar, _vend, rurl, rrev, rtag, rroot, rnar, _rvend, ne):
  %Equal.sym(Bool, String.eq(tag, rtag), False{}, ne)
    : {Bool.and(Bool.not(String.is_empty(url)), Bool.and(Book.same.url(dir, url, rurl), Bool.and(_,
        Bool.and(Book.same.if(rev, rrev), Bool.and(Book.same.root(root, rroot), Book.same.if(nar, rnar))))))
      == False{} : Bool}
  repo_and_false(dir, url, rurl)

# LAW: a value the ask gives, and the record has otherwise, is not the same
law given_differs:
  for +asked: String
  for +rec: String
  for given: {String.is_empty(asked) == False{} : Bool}
  for ne: {String.eq(asked, rec) == False{} : Bool}
  {Book.same.if(asked, rec) == False{} : Bool}

def given_differs(asked, rec, given, ne):
  %Equal.sym(Bool, String.is_empty(asked), False{}, given) : {Bool.or(_, String.eq(asked, rec)) == False{} : Bool}
  %Equal.sym(Bool, String.eq(asked, rec), False{}, ne) : {Bool.or(False{}, _) == False{} : Bool}
  {==}

def Laws.other_commit_no_answer(dir, url, rev, tag, root, nar, _vend, rurl, rrev, rtag, rroot, rnar, _rvend, given, ne):
  %Equal.sym(Bool, Book.same.if(rev, rrev), False{}, given_differs(rev, rrev, given, ne))
    : {Bool.and(Bool.not(String.is_empty(url)), Bool.and(Book.same.url(dir, url, rurl), Bool.and(String.eq(tag, rtag),
        Bool.and(_, Bool.and(Book.same.root(root, rroot), Book.same.if(nar, rnar)))))) == False{} : Bool}
  %Equal.sym(Bool, Bool.and(String.eq(tag, rtag), False{}), False{}, Str.and_false(String.eq(tag, rtag)))
    : {Bool.and(Bool.not(String.is_empty(url)), Bool.and(Book.same.url(dir, url, rurl), _)) == False{} : Bool}
  repo_and_false(dir, url, rurl)

def Laws.other_entry_no_answer(dir, _name, _hash, entry, src, _rn, rh, re, rsrc, given, ne):
  %Equal.sym(Bool, Book.same.if(entry, re), False{}, given_differs(entry, re, given, ne))
    : {Bool.and(Bool.not(String.is_empty(rh)), Bool.and(_, Book.source.answers(dir, src, rsrc))) == False{} : Bool}
  Str.and_false(Bool.not(String.is_empty(rh)))
