# ez.toml never holds a value that would make it say something else. ez writes
# a value as it is, so a `"` or a `\` would mean something else to a TOML
# reader, and at a control character, U+0000 to U+001F and U+007F but for a
# tab, ez's reader stops: the file would be cut short there, and what stood
# after it would be gone at the next read. The controls are the reader's own
# rule (`E.str.bad`), so none it stops at is missed. A value that holds one is
# refused wherever it comes from: on the command line, where nothing is
# written, and in a hand-written ledger, where a literal string or an escape
# such as "\r" can spell it and every command that reads the ledger refuses,
# saying which key. A `[workspace]` table's `members` and `exclude` are held
# to the same, and so is what ez.lock.toml records.
import Base
import emerging-eztoml@0.11.0.0/main.bend as E
import ../src/ledger/manifest.bend as M
import ../src/ledger/render.bend as Rend
import ../src/init/plan.bend as IP
import ../src/lock/plan.bend as P
import ../src/ws/workspace.bend as W

# the characters no written value may hold. Law vocabulary: ez never calls
# these.
def unfit(+ch: Char) -> Bool:
  Bool.or(Char.is_eq(ch, '"'), Bool.or(Char.is_eq(ch, '\\'), E.str.bad(Char.to_u32(ch), False{})))

# whether every dependency's strings are free of them, its name among them
def clean.src(src: M.Source) -> Bool:
  match src:
    case M.Hub{named}:
      M.clean(named)
    case M.Git{url, rev, tag, root, nar, _vend}:
      Bool.and(Bool.and(M.clean(url), M.clean(rev)), Bool.and(M.clean(tag), Bool.and(M.clean(root), M.clean(nar))))
    case M.Member{path, named}:
      Bool.and(M.clean(path), M.clean(named))

# whether every dependency's are
def clean.deps(ds: List<&2, M.Dep>) -> Bool:
  match ds:
    case []:
      True{}
    case M.Dep{name, hash, entry, src} <> tl:
      rest = clean.deps(tl)
      Bool.and(Bool.and(Bool.and(M.clean(name), M.clean(hash)), Bool.and(M.clean(entry), clean.src(src))), rest)

# whether every pinned CLI's are
def clean.tools(ts: List<&2, M.Cli>) -> Bool:
  match ts:
    case []:
      True{}
    case M.Cli{name, entry, bin, src} <> tl:
      rest = clean.tools(tl)
      Bool.and(Bool.and(Bool.and(M.clean(name), M.clean(entry)), Bool.and(M.clean(bin), clean.src(src))), rest)

# whether everything a ledger holds is
def quiet(mm: M.Manifest) -> Bool:
  M.Manifest{n, e, b, h, pa, pv, ds, ts} = mm
  Bool.and(Bool.and(Bool.and(M.clean(n), M.clean(e)), Bool.and(M.clean(b), M.clean(h))),
    Bool.and(Bool.and(M.clean(pa), M.clean(pv)), Bool.and(clean.deps(ds), clean.tools(ts))))

# LAW: a string that holds one of them, anywhere in it, is not one ez writes
law clean_refuses:
  for +pre: String
  for +ch: Char
  for +post: String
  for stop: {unfit(ch) == True{} : Bool}
  {Rend.clean(pre ++ SCon{ch, post}) == False{} : Bool}

# LAW: a ledger that is read holds none in any name or value, so no write of it
# can be cut short or changed in what it says
law read_holds_only_clean:
  for +text: String
  for +mm: M.Manifest
  for ev: {M.parse(text) == M.Good{mm} : M.Read}
  {quiet(mm) == True{} : Bool}

# LAW: `ez init` refuses a name that holds one, and writes nothing
law init_refuses_unfit_name:
  for +name: String
  for +entry: String
  for +desc: String
  for +ignore: Maybe<&2, String>
  for +main: Maybe<&2, String>
  for +lib: Maybe<&2, String>
  for +pre: String
  for +ch: Char
  for +post: String
  for stop: {unfit(ch) == True{} : Bool}
  for has: {IP.name.or(name) == pre ++ SCon{ch, post} : String}
  {IP.plan(IP.World{name, entry, desc, None{}, ignore, main, lib}) == P.Plan{[], P.Refused{Rend.unrenderable()}}
    : P.Plan}

# LAW: and an entry that holds one
law init_refuses_unfit_entry:
  for +name: String
  for +entry: String
  for +desc: String
  for +ignore: Maybe<&2, String>
  for +main: Maybe<&2, String>
  for +lib: Maybe<&2, String>
  for +pre: String
  for +ch: Char
  for +post: String
  for stop: {unfit(ch) == True{} : Bool}
  for has: {IP.entry.or(entry) == pre ++ SCon{ch, post} : String}
  {IP.plan(IP.World{name, entry, desc, None{}, ignore, main, lib}) == P.Plan{[], P.Refused{Rend.unrenderable()}}
    : P.Plan}

# whether every text of a list is free of such a character
def clean.all(ts: List<&2, String>) -> Bool:
  match ts:
    case []:
      True{}
    case hd <> tl:
      rest = clean.all(tl)
      Bool.and(M.clean(hd), rest)

# LAW: a `[workspace]` table that is read came of `members` and `exclude`
# that hold none, so the root's ledger can be written back
law workspace_holds_only_clean:
  for +ms: List<&2, String>
  for +ex: List<&2, String>
  for +sh: List<&2, M.Dep>
  for +spec: W.Spec
  for ev: {W.table.go(Some{ms}, Some{ex}, sh) == W.Root{spec} : W.Read}
  {Bool.and(clean.all(ms), clean.all(ex)) == True{} : Bool}

# LAW: and the same of what ez.lock.toml records
law lock_refuses:
  for +pre: String
  for +ch: Char
  for +post: String
  for stop: {unfit(ch) == True{} : Bool}
  {P.clean(pre ++ SCon{ch, post}) == False{} : Bool}
