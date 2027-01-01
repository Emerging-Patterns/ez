# Proofs for laws/ReplacedKeyIsSaid.bend.
import Base
import ../src/check/eq.bend as Eq
import ../src/check/str.bend as Str
import ../src/add/rekeyed.bend as R
import ../src/ws/workspace.bend as W
import ../src/ledger/manifest.bend as M
import ../src/lock/book.bend as Book
import ../src/pkg/path.bend as Path
import ../src/tool/named.bend as N
import ../src/lock/plan.bend as P
import ../src/ws/folded.bend as Fold
import ../src/ws/shared.bend as Sh
import ../laws/ReplacedKeyIsSaid.bend as Laws

def Laws.a_hub_package_is_its_name(one, other):
  {==}

def Laws.a_git_package_is_its_repository_and_folder(
  url,
  rev,
  tag,
  root,
  nar,
  vend,
  other,
  rev2,
  tag2,
  folder,
  nar2,
  vend2
):
  {==}

def Laws.a_hub_package_is_no_git_one(nv, url, rev, tag, root, nar, vend):
  {==}

# a line is there exactly when not held back
def picked(
  b: Bool,
  +text: String
) -> {List.is_empty(&2, String, Bool.pick(List<&2, String>, b, [], [text])) == b : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def Laws.said_exactly_when_the_package_changes(file, key, was, now):
  picked(R.same(was, now), file ++ ": " ++ key ++ " was " ++ R.shown(was) ++ ", now " ++ R.shown(now))

def Laws.the_line_names_key_and_packages(file, key, was, now, other):
  %Equal.sym(Bool, R.same(was, now), False{}, other)
    : {Bool.pick(List<&2, String>, _, [], [file ++ ": " ++ key ++ " was " ++ R.shown(was) ++ ", now " ++ R.shown(now)])
      == [file ++ ": " ++ key ++ " was " ++ R.shown(was) ++ ", now " ++ R.shown(now)] : List<&2, String>}
  {==}

def Laws.every_section_is_asked(file, wsh, nsh, was, before, dep, behind):
  match before:
    case []:
      {==}
    case +hd <> +tl:
      +one : List<&2, String> = R.section(file, wsh, nsh, was, hd)
      +rest : List<&2, String> = R.sections(file, wsh, nsh, was, tl)
      +after : List<&2, String> = List.append(&2, String, R.section(file, wsh, nsh, was, dep),
        R.sections(file, wsh, nsh, was, behind))
      Equal.trans(List<&2, String>,
        List.append(&2, String, one, R.sections(file, wsh, nsh, was, List.append(&2, M.Dep, tl, dep <> behind))),
        List.append(&2, String, one, List.append(&2, String, rest, after)),
        List.append(&2, String, List.append(&2, String, one, rest), after),
        Equal.cong(List<&2, String>, List<&2, String>, y => List.append(&2, String, one, y),
          R.sections(file, wsh, nsh, was, List.append(&2, M.Dep, tl, dep <> behind)),
          List.append(&2, String, rest, after),
          Laws.every_section_is_asked(file, wsh, nsh, was, tl, dep, behind)),
        Equal.sym(List<&2, String>, List.append(&2, String, List.append(&2, String, one, rest), after),
          List.append(&2, String, one, List.append(&2, String, rest, after)),
          Str.list_append_assoc(String, one, rest, after)))

# nothing appended to a list is the list
def nil_right(+xs: List<&2, String>) -> {List.append(&2, String, xs, []) == xs : List<&2, String>}:
  match xs:
    case []:
      {==}
    case +h <> +t:
      Equal.cong(List<&2, String>, List<&2, String>, y => h <> y, List.append(&2, String, t, []), t, nil_right(t))

# one ledger alone says its own sections
def alone(
  led: R.Led,
  +wsh: List<&2, M.Dep>,
  +nsh: List<&2, M.Dep>,
  +rest: List<&2, R.Led>
) -> {R.ledgers(led <> rest, wsh, nsh)
  == List.append(&2, String, R.ledgers([led], wsh, nsh), R.ledgers(rest, wsh, nsh)) : List<&2, String>}:
  match led:
    case R.Led{+dir, +was, +now}:
      +own : List<&2, String> = R.sections(Path.join(dir, "ez.toml"), wsh, nsh, R.deps(dir, was), R.deps(dir, now))
      Equal.cong(List<&2, String>, List<&2, String>, y => List.append(&2, String, y, R.ledgers(rest, wsh, nsh)),
        own, List.append(&2, String, own, []), Equal.sym(List<&2, String>, List.append(&2, String, own, []), own,
          nil_right(own)))

def Laws.every_ledger_is_asked(before, led, behind, wsh, nsh):
  match before:
    case []:
      alone(led, wsh, nsh, behind)
    case +hd <> +tl:
      +one : List<&2, String> = R.ledgers([hd], wsh, nsh)
      +rest : List<&2, String> = R.ledgers(tl, wsh, nsh)
      +after : List<&2, String> = List.append(&2, String, R.ledgers([led], wsh, nsh), R.ledgers(behind, wsh, nsh))
      +all : List<&2, String> = R.ledgers(List.append(&2, R.Led, tl, led <> behind), wsh, nsh)
      Equal.trans(List<&2, String>, R.ledgers(hd <> List.append(&2, R.Led, tl, led <> behind), wsh, nsh),
        List.append(&2, String, one, all),
        List.append(&2, String, R.ledgers(hd <> tl, wsh, nsh), after),
        alone(hd, wsh, nsh, List.append(&2, R.Led, tl, led <> behind)),
        Equal.trans(List<&2, String>, List.append(&2, String, one, all),
          List.append(&2, String, one, List.append(&2, String, rest, after)),
          List.append(&2, String, R.ledgers(hd <> tl, wsh, nsh), after),
          Equal.cong(List<&2, String>, List<&2, String>, y => List.append(&2, String, one, y), all,
            List.append(&2, String, rest, after), Laws.every_ledger_is_asked(tl, led, behind, wsh, nsh)),
          Equal.trans(List<&2, String>, List.append(&2, String, one, List.append(&2, String, rest, after)),
            List.append(&2, String, List.append(&2, String, one, rest), after),
            List.append(&2, String, R.ledgers(hd <> tl, wsh, nsh), after),
            Equal.sym(List<&2, String>, List.append(&2, String, List.append(&2, String, one, rest), after),
              List.append(&2, String, one, List.append(&2, String, rest, after)),
              Str.list_append_assoc(String, one, rest, after)),
            Equal.cong(List<&2, String>, List<&2, String>, y => List.append(&2, String, y, after),
              List.append(&2, String, one, rest), R.ledgers(hd <> tl, wsh, nsh),
              Equal.sym(List<&2, String>, R.ledgers(hd <> tl, wsh, nsh), List.append(&2, String, one, rest),
                alone(hd, wsh, nsh, tl))))))

# with nothing shared, no section takes anything
def takes_none(+key: String, source: M.Source) -> {R.takes([], key, source) == False{} : Bool}:
  match source:
    case M.Hub{_nv}:
      {==}
    case M.Git{_url, _rev, _tag, _root, _nar, _vend}:
      {==}
    case M.Member{_path, _named}:
      {==}

def Laws.a_new_key_says_nothing(file, key, hash, entry, source, wsh, nsh, was, new):
  %Equal.sym(Bool, Sh.has(was, key), False{}, new)
    : {R.section.at(_, file, key, wsh, nsh, M.source.dep(M.find(was, key)), source) == [] : List<&2, String>}
  {==}

def Laws.a_section_is_said(file, key, wsh, nsh, was, now):
  +before : M.Source = R.resolved(R.takes(wsh, key, was), wsh, key, was)
  +after : M.Source = R.resolved(R.takes(nsh, key, now), nsh, key, now)
  picked(Bool.or(R.followed(wsh, nsh, key, before, after), R.same(before, after)),
    file ++ ": " ++ key ++ " was " ++ R.shown(before) ++ ", now " ++ R.shown(after))

# a source that is nobody's own stands for itself
def alone_source(
  +key: String,
  +source: M.Source
) -> {R.resolved(R.takes([], key, source), [], key, source) == source : M.Source}:
  %Equal.sym(Bool, R.takes([], key, source), False{}, takes_none(key, source))
    : {R.resolved(_, [], key, source) == source : M.Source}
  {==}

def Laws.a_lone_ledger_says_what_changed(file, key, hash, entry, source, was, there):
  +old : M.Source = M.source.dep(M.find(was, key))
  %Equal.sym(Bool, Sh.has(was, key), True{}, there)
    : {List.is_empty(&2, String, R.section.at(_, file, key, [], [], old, source)) == R.same(old, source) : Bool}
  Equal.trans(Bool, List.is_empty(&2, String, R.section.was(file, key, [], [], old, source)),
    Bool.or(False{}, R.same(R.resolved(R.takes([], key, old), [], key, old),
      R.resolved(R.takes([], key, source), [], key, source))),
    R.same(old, source),
    Laws.a_section_is_said(file, key, [], [], old, source),
    Equal.trans(Bool,
      R.same(R.resolved(R.takes([], key, old), [], key, old), R.resolved(R.takes([], key, source), [], key, source)),
      R.same(old, R.resolved(R.takes([], key, source), [], key, source)),
      R.same(old, source),
      Equal.cong(M.Source, Bool, y => R.same(y, R.resolved(R.takes([], key, source), [], key, source)),
        R.resolved(R.takes([], key, old), [], key, old), old, alone_source(key, old)),
      Equal.cong(M.Source, Bool, y => R.same(old, y),
        R.resolved(R.takes([], key, source), [], key, source), source, alone_source(key, source))))

# a text is the same as itself, so a source is of one package with itself
def same_self(source: M.Source) -> {R.same(source, source) == True{} : Bool}:
  match source:
    case M.Hub{+nv}:
      Eq.string_eq_self(N.name.of(nv))
    case M.Git{+url, _rev, _tag, +root, _nar, _vend}:
      %Equal.sym(Bool, String.eq(url, url), True{}, Eq.string_eq_self(url))
        : {Bool.and(_, String.eq(M.root.or(root), M.root.or(root))) == True{} : Bool}
      Eq.string_eq_self(M.root.or(root))
    case M.Member{_path, _named}:
      {==}

# a conjunction that holds, holds on each side
def and_left(a: Bool, +b: Bool, both: {Bool.and(a, b) == True{} : Bool}) -> {a == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      both

def and_right(a: Bool, +b: Bool, both: {Bool.and(a, b) == True{} : Bool}) -> {b == True{} : Bool}:
  match a:
    case True{}:
      both
    case False{}:
      match b:
        case True{}:
          {==}
        case False{}:
          both

# and one that does not is false once its second side is
def not_false(b: Bool, +not: {Bool.not(b) == True{} : Bool}) -> {b == False{} : Bool}:
  match b:
    case True{}:
      Equal.sym(Bool, False{}, True{}, not)
    case False{}:
      {==}

def Laws.a_section_left_to_the_entry_has_its_line(wsh, nsh, key, before, after, taken, left):
  +old : M.Source = R.shared(wsh, key)
  +new : M.Source = R.shared(nsh, key)
  +has : {Bool.and(Sh.has(wsh, key), Sh.has(nsh, key)) == True{} : Bool} =
    and_left(Bool.and(Sh.has(wsh, key), Sh.has(nsh, key)),
      Bool.and(Bool.not(R.same(old, new)), Bool.and(R.same(before, old), R.same(after, new))), left)
  +moved : {Bool.not(R.same(old, new)) == True{} : Bool} =
    and_left(Bool.not(R.same(old, new)), Bool.and(R.same(before, old), R.same(after, new)),
      and_right(Bool.and(Sh.has(wsh, key), Sh.has(nsh, key)),
        Bool.and(Bool.not(R.same(old, new)), Bool.and(R.same(before, old), R.same(after, new))), left))
  %Equal.sym(Bool, Sh.has(wsh, key), True{}, and_left(Sh.has(wsh, key), Sh.has(nsh, key), has))
    : {List.is_empty(&2, String, R.entry.at(_, key, old, new, taken)) == False{} : Bool}
  %Equal.sym(Bool, R.same(old, new), False{}, not_false(R.same(old, new), moved))
    : {List.is_empty(&2, String, R.entry.line(_, key, old, new, taken)) == False{} : Bool}
  {==}

# whether the entry moved or not, one of the two holds the line back
def stayed(
  b: Bool,
  +text: String
) -> {Bool.pick(List<&2, String>, Bool.or(Bool.and(Bool.not(b), True{}), b), [], [text]) == [] : List<&2, String>}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def Laws.a_section_that_stays_shared_says_nothing(file, key, wsh, nsh, was, now, took, takes, there, still):
  +old : M.Source = R.shared(wsh, key)
  +new : M.Source = R.shared(nsh, key)
  %Equal.sym(Bool, R.takes(wsh, key, was), True{}, took)
    : {R.line(file, key, R.resolved(_, wsh, key, was), R.resolved(R.takes(nsh, key, now), nsh, key, now),
      R.followed(wsh, nsh, key, R.resolved(_, wsh, key, was), R.resolved(R.takes(nsh, key, now), nsh, key, now)))
      == [] : List<&2, String>}
  %Equal.sym(Bool, R.takes(nsh, key, now), True{}, takes)
    : {R.line(file, key, old, R.resolved(_, nsh, key, now),
      R.followed(wsh, nsh, key, old, R.resolved(_, nsh, key, now))) == [] : List<&2, String>}
  %Equal.sym(Bool, Sh.has(wsh, key), True{}, there)
    : {R.line(file, key, old, new, Bool.and(Bool.and(_, Sh.has(nsh, key)),
      Bool.and(Bool.not(R.same(old, new)), Bool.and(R.same(old, old), R.same(new, new))))) == [] : List<&2, String>}
  %Equal.sym(Bool, Sh.has(nsh, key), True{}, still)
    : {R.line(file, key, old, new, Bool.and(_,
      Bool.and(Bool.not(R.same(old, new)), Bool.and(R.same(old, old), R.same(new, new))))) == [] : List<&2, String>}
  %Equal.sym(Bool, R.same(old, old), True{}, same_self(old))
    : {R.line(file, key, old, new, Bool.and(Bool.not(R.same(old, new)), Bool.and(_, R.same(new, new))))
      == [] : List<&2, String>}
  %Equal.sym(Bool, R.same(new, new), True{}, same_self(new))
    : {R.line(file, key, old, new, Bool.and(Bool.not(R.same(old, new)), _)) == [] : List<&2, String>}
  stayed(R.same(old, new), file ++ ": " ++ key ++ " was " ++ R.shown(old) ++ ", now " ++ R.shown(new))

def Laws.every_shared_entry_is_asked(wsh, nsh, before, key, hash, entry, source, behind, ls):
  match before:
    case []:
      {==}
    case +hd <> +tl:
      match hd:
        case M.Dep{+k, h, e, +s}:
          +one : List<&2, String> = R.entry.at(Sh.has(wsh, k), k, R.shared(wsh, k), s,
            R.from(R.takers(ls, wsh, nsh, k)))
          +rest : List<&2, String> = R.entries(wsh, nsh, tl, ls)
          +after : List<&2, String> = List.append(&2, String,
            R.entry.at(Sh.has(wsh, key), key, R.shared(wsh, key), source, R.from(R.takers(ls, wsh, nsh, key))),
            R.entries(wsh, nsh, behind, ls))
          +all : List<&2, String> = R.entries(wsh, nsh,
            List.append(&2, M.Dep, tl, M.Dep{key, hash, entry, source} <> behind), ls)
          Equal.trans(List<&2, String>, List.append(&2, String, one, all),
            List.append(&2, String, one, List.append(&2, String, rest, after)),
            List.append(&2, String, List.append(&2, String, one, rest), after),
            Equal.cong(List<&2, String>, List<&2, String>, y => List.append(&2, String, one, y), all,
              List.append(&2, String, rest, after),
              Laws.every_shared_entry_is_asked(wsh, nsh, tl, key, hash, entry, source, behind, ls)),
            Equal.sym(List<&2, String>, List.append(&2, String, List.append(&2, String, one, rest), after),
              List.append(&2, String, one, List.append(&2, String, rest, after)),
              Str.list_append_assoc(String, one, rest, after)))

def Laws.a_shared_entry_is_said_when_it_changes(key, was, now, taken, other):
  %Equal.sym(Bool, R.same(was, now), False{}, other)
    : {R.entry.line(_, key, was, now, taken)
      == ["ez.toml: the workspace's " ++ key ++ " was " ++ R.shown(was) ++ ", now " ++ R.shown(now) ++ taken]
      : List<&2, String>}
  {==}

def Laws.a_shared_entry_of_one_package_says_nothing(key, was, now, taken, one):
  %Equal.sym(Bool, R.same(was, now), True{}, one)
    : {R.entry.line(_, key, was, now, taken) == [] : List<&2, String>}
  {==}

# a name put in front, or not
def put_alone(
  hit: Bool,
  +name: String,
  +rest: List<&2, String>
) -> {R.takers.put(hit, name, rest) == List.append(&2, String, R.takers.put(hit, name, []), rest) : List<&2, String>}:
  match hit:
    case True{}:
      {==}
    case False{}:
      {==}

# one more ledger in front adds its name or nothing
def taker_alone(
  led: R.Led,
  +wsh: List<&2, M.Dep>,
  +nsh: List<&2, M.Dep>,
  +key: String,
  +rest: List<&2, R.Led>
) -> {R.takers(led <> rest, wsh, nsh, key)
  == List.append(&2, String, R.takers([led], wsh, nsh, key), R.takers(rest, wsh, nsh, key)) : List<&2, String>}:
  match led:
    case R.Led{+dir, +was, +now}:
      put_alone(R.taking(R.Led{dir, was, now}, wsh, nsh, key), R.taker(String.is_empty(dir), dir),
        R.takers(rest, wsh, nsh, key))

def Laws.every_taker_is_asked(before, led, behind, wsh, nsh, key):
  match before:
    case []:
      taker_alone(led, wsh, nsh, key, behind)
    case +hd <> +tl:
      +one : List<&2, String> = R.takers([hd], wsh, nsh, key)
      +rest : List<&2, String> = R.takers(tl, wsh, nsh, key)
      +after : List<&2, String> = List.append(&2, String, R.takers([led], wsh, nsh, key),
        R.takers(behind, wsh, nsh, key))
      +all : List<&2, String> = R.takers(List.append(&2, R.Led, tl, led <> behind), wsh, nsh, key)
      +both : List<&2, String> = R.takers(hd <> tl, wsh, nsh, key)
      Equal.trans(List<&2, String>, R.takers(hd <> List.append(&2, R.Led, tl, led <> behind), wsh, nsh, key),
        List.append(&2, String, one, all),
        List.append(&2, String, both, after),
        taker_alone(hd, wsh, nsh, key, List.append(&2, R.Led, tl, led <> behind)),
        Equal.trans(List<&2, String>, List.append(&2, String, one, all),
          List.append(&2, String, one, List.append(&2, String, rest, after)),
          List.append(&2, String, both, after),
          Equal.cong(List<&2, String>, List<&2, String>, y => List.append(&2, String, one, y), all,
            List.append(&2, String, rest, after), Laws.every_taker_is_asked(tl, led, behind, wsh, nsh, key)),
          Equal.trans(List<&2, String>, List.append(&2, String, one, List.append(&2, String, rest, after)),
            List.append(&2, String, List.append(&2, String, one, rest), after),
            List.append(&2, String, both, after),
            Equal.sym(List<&2, String>, List.append(&2, String, List.append(&2, String, one, rest), after),
              List.append(&2, String, one, List.append(&2, String, rest, after)),
              Str.list_append_assoc(String, one, rest, after)),
            Equal.cong(List<&2, String>, List<&2, String>, y => List.append(&2, String, y, after),
              List.append(&2, String, one, rest), both,
              Equal.sym(List<&2, String>, both, List.append(&2, String, one, rest),
                taker_alone(hd, wsh, nsh, key, tl))))))

def Laws.the_lines_come_after_the_plan(es, lines):
  {==}

def Laws.a_refused_plan_says_nothing(es, why, lines):
  {==}

def Laws.an_add_says_what_it_replaced(ws, own, es, outcome):
  {==}

def Laws.a_lone_ledger_is_read_before_and_after(own, es):
  {==}

def Laws.every_ledger_is_read(before, both, behind):
  match before:
    case []:
      {==}
    case +hd <> +tl:
      match hd:
        case Fold.Both{+dir, +book, +wr}:
          +one : R.Led = R.Led{dir, Book.text(book), Fold.written.or(wr, Book.text(book))}
          Equal.cong(List<&2, R.Led>, List<&2, R.Led>, y => one <> y,
            R.seen(List.append(&2, Fold.Both, tl, both <> behind)),
            List.append(&2, R.Led, R.seen(tl), R.seen(both <> behind)),
            Laws.every_ledger_is_read(tl, both, behind))

def Laws.every_line_is_looked_for(dir, was, now, tl):
  {==}

def Laws.every_line_is_said(before, line, behind):
  match before:
    case []:
      {==}
    case +hd <> +tl:
      Equal.cong(List<&2, P.Effect>, List<&2, P.Effect>, y => P.Say{hd} <> y,
        R.says(List.append(&2, String, tl, line <> behind)),
        List.append(&2, P.Effect, R.says(tl), P.Say{line} <> R.says(behind)),
        Laws.every_line_is_said(tl, line, behind))

def Laws.a_workspace_is_read_by_its_table(at, rel, book, fs, listing, lock, own, es):
  {==}

def Laws.a_workspace_table_names_its_ledgers(spec, book, fs, run, es):
  {==}
