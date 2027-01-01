# Proofs for laws/UnservedHashNamesMembers.bend.
import Base
import ../src/check/eq.bend as Eq
import ../src/check/str.bend as Str
import ../src/lock/lock.bend as L
import ../src/lock/plan.bend as LP
import ../src/pkg/pkg.bend as K
import ../src/ws/joint.bend as J
import ../src/ws/unserved.bend as R
import ../src/ws/up.bend as U
import ../src/lock/world.bend as LW
import ../laws/UnservedHashNamesMembers.bend as Laws

# a text begins with what was put at its front
def starts(+front: String, +back: String) -> {String.starts_with(front ++ back, front) == True{} : Bool}:
  match front:
    case SNil{}:
      {==}
    case SCon{+h, +t}:
      %Equal.sym(Bool, Char.is_eq(h, h), True{}, Eq.char_eq_self(h))
        : {String.starts_with.go.if(t, String.append(t, back), _) == True{} : Bool}
      starts(t, back)

def Laws.every_unserved_hash_is_read(file, hash, path, tl, hub, why):
  %Equal.sym(Bool, String.starts_with(LW.hub.why(False{}, hash, hub, why), LW.unnamed(hash)), True{},
    starts(LW.unnamed(hash), hub ++ " did not serve it (" ++ why ++
      "). A package taken from git is recorded with `ez add`. " ++
      "If you changed its tag or rev in ez.toml, change it back and `ez add` the new one, which " ++
      "moves the import lines too."))
    : {R.asked.pick(_, hash, R.asked(tl, LW.hub.why(False{}, hash, hub, why))) == hash : String}
  {==}

def Laws.every_file_is_read(before, at, text, behind):
  match before:
    case []:
      {==}
    case +hd <> +tl:
      match hd:
        case K.Source{+a, +t}:
          +one : List<&2, R.Line> = R.lines.file(a, K.header(t))
          +rest : List<&2, R.Line> = R.lines(tl)
          +after : List<&2, R.Line> = List.append(&2, R.Line, R.lines.file(at, K.header(text)), R.lines(behind))
          +all : List<&2, R.Line> = R.lines(List.append(&2, K.Source, tl, K.Source{at, text} <> behind))
          Equal.trans(List<&2, R.Line>, List.append(&2, R.Line, one, all),
            List.append(&2, R.Line, one, List.append(&2, R.Line, rest, after)),
            List.append(&2, R.Line, List.append(&2, R.Line, one, rest), after),
            Equal.cong(List<&2, R.Line>, List<&2, R.Line>, y => List.append(&2, R.Line, one, y), all,
              List.append(&2, R.Line, rest, after), Laws.every_file_is_read(tl, at, text, behind)),
            Equal.sym(List<&2, R.Line>, List.append(&2, R.Line, List.append(&2, R.Line, one, rest), after),
              List.append(&2, R.Line, one, List.append(&2, R.Line, rest, after)),
              Str.list_append_assoc(R.Line, one, rest, after)))

def Laws.an_import_by_hash_is_a_line(file, spec, tl, hub):
  %Equal.sym(Bool, K.is_hub(spec), True{}, hub)
    : {List.append(&2, R.Line, Bool.pick(List<&2, R.Line>, _,
        [R.Line{file, L.spec.hash(spec), String.drop(spec, Nat.add(1n, String.length(L.spec.hash(spec))))}], []),
        R.lines.file(file, tl))
      == R.Line{file, L.spec.hash(spec), String.drop(spec, Nat.add(1n, String.length(L.spec.hash(spec))))}
        <> R.lines.file(file, tl) : List<&2, R.Line>}
  {==}

def Laws.the_paths_are_those_of_the_hash(file, hash, path, tl):
  %Equal.sym(Bool, String.eq(hash, hash), True{}, Eq.string_eq_self(hash))
    : {R.path.put(_, path, R.paths(tl, hash)) == path <> R.paths(tl, hash) : List<&2, String>}
  {==}

def Laws.a_member_is_named_exactly_when_a_line_can_mean_it(name, dir, now, root, fs, rest, paths, by):
  {==}

def Laws.a_member_that_holds_them_is_named(cand, rest):
  {==}

def Laws.a_member_that_lacks_one_is_not(cand, rest):
  {==}

def Laws.holding_one_of_them_is_enough(root, fs, file, by):
  {==}

def Laws.every_file_of_the_package_has_its_place(root, file, files):
  {==}

def Laws.holding_every_path_is_holding_each(files, path, paths):
  {==}

def Laws.every_member_is_a_candidate(before, mb, behind, tree):
  match before:
    case []:
      {==}
    case +hd <> +tl:
      +one : List<&2, R.Cand> = R.cand(hd, tree)
      +rest : List<&2, R.Cand> = R.cands(tl, tree)
      +after : List<&2, R.Cand> = List.append(&2, R.Cand, R.cand(mb, tree), R.cands(behind, tree))
      +all : List<&2, R.Cand> = R.cands(List.append(&2, J.Member, tl, mb <> behind), tree)
      Equal.trans(List<&2, R.Cand>, List.append(&2, R.Cand, one, all),
        List.append(&2, R.Cand, one, List.append(&2, R.Cand, rest, after)),
        List.append(&2, R.Cand, List.append(&2, R.Cand, one, rest), after),
        Equal.cong(List<&2, R.Cand>, List<&2, R.Cand>, y => List.append(&2, R.Cand, one, y), all,
          List.append(&2, R.Cand, rest, after), Laws.every_member_is_a_candidate(tl, mb, behind, tree)),
        Equal.sym(List<&2, R.Cand>, List.append(&2, R.Cand, List.append(&2, R.Cand, one, rest), after),
          List.append(&2, R.Cand, one, List.append(&2, R.Cand, rest, after)),
          Str.list_append_assoc(R.Cand, one, rest, after)))

def Laws.a_member_is_its_walk(hash, root, fs, sums, name, dir):
  {==}

def Laws.a_published_member_is_written_by_name(hash, root, fs, sums, nv, name, dir):
  {==}

def Laws.every_file_of_the_package_counts(at, sum, tl):
  {==}

def Laws.every_named_member_is_shown(name, dir, now, root, fs, tl):
  {==}

def Laws.the_members_named_are_of_the_hash(ls, cs, hash):
  {==}

def Laws.a_file_that_imports_it_is_said(file, hash, path, tl):
  %Equal.sym(Bool, String.eq(hash, hash), True{}, Eq.string_eq_self(hash))
    : {R.file.put(_, file, R.files(tl, hash))
      == R.once.put(R.among(R.files(tl, hash), file), file, R.files(tl, hash)) : List<&2, String>}
  {==}

# nothing put behind a text leaves it
def nothing_behind(+text: String) -> {text ++ "" == text : String}:
  match text:
    case SNil{}:
      {==}
    case SCon{+h, +t}:
      Equal.cong(String, String, y => SCon{h, y}, t ++ "", t, nothing_behind(t))

def Laws.no_member_nothing_more(es, why, hash, by):
  Equal.cong(String, LP.Plan, y => LP.Plan{es, LP.Refused{y}}, why ++ "", why, nothing_behind(why))

def Laws.only_the_reason_changes(es, why, text):
  {==}

def Laws.a_lock_that_goes_through_is_left_alone(es, text):
  {==}

def Laws.another_reason_is_left_alone(ls, ms, tree, hash, pl):
  {==}

def Laws.a_workspace_lock_is_judged(book, spec, fs, lock, listing, pl, look):
  %Equal.sym(Bool, R.worth(R.why.of(pl)), True{}, look)
    : {R.hinted.when(_, U.Back{book, spec, fs, lock}, listing, pl)
      == R.hinted.files(book, fs, R.own(listing), pl) : LP.Plan}
  {==}

def Laws.the_judging(book, fs, files, pl):
  {==}

def Laws.a_named_hash_is_told(ls, ms, tree, hash, pl):
  {==}

# whether or not a reason is looked into
def lone(
  look: Bool,
  +listing: LW.Listing,
  +pl: LP.Plan
) -> {R.hinted.when(look, U.Alone{}, listing, pl) == pl : LP.Plan}:
  match look:
    case True{}:
      {==}
    case False{}:
      {==}

def Laws.a_lone_project_is_left_alone(listing, pl):
  lone(R.worth(R.why.of(pl)), listing, pl)

def Laws.a_lock_that_goes_through_is_read_for_nothing(back, listing, es):
  {==}

def Laws.a_refusal_about_something_else_is_read_for_nothing(back, listing, es, why, other):
  %Equal.sym(Bool, R.worth(why), False{}, other)
    : {R.hinted.when(_, back, listing, LP.Plan{es, LP.Refused{why}}) == LP.Plan{es, LP.Refused{why}} : LP.Plan}
  {==}

def Laws.an_unserved_hash_is_looked_into(digest, hub, why):
  {==}
