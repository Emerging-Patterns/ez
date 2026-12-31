# `ez add` says it when it puts another package under a key that is taken, as
# `--rename` onto a key does: one line with the key, what was there and what is
# there now, and for a workspace root's shared entry the ledgers that take it.
# Another package is another hub name, or another repository or folder of one.
# Another version or commit of the same package says nothing.
#
# The lines are decided by `R.lines` from the ledgers as they were and as the
# plan leaves them, which `R.leds` reads off the plan, and `R.told` puts them
# after the plan's effects (`R.rekeyed`). That add/run.bend reads the ledger on
# disk and calls it is IO and trusted (src/ez/app.bend).
import Base
import ../src/add/rekeyed.bend as R
import ../src/ws/workspace.bend as W
import ../src/ws/joint.bend as J
import ../src/lock/world.bend as LW
import ../src/lock/book.bend as Book
import ../src/ledger/manifest.bend as M
import ../src/lock/plan.bend as P
import ../src/tool/named.bend as N
import ../src/ws/folded.bend as Fold
import ../src/ws/relock.bend as Rel
import ../src/ws/shared.bend as Sh

# LAW: two hub sources are of one package exactly when their names are, the
# version after `@` not counting
law a_hub_package_is_its_name:
  for +one: String
  for +other: String
  {R.same(M.Hub{one}, M.Hub{other}) == String.eq(N.name.of(one), N.name.of(other)) : Bool}

# LAW: two git sources are of one package exactly when they are of one
# repository and folder, whatever the commit, the tag and the hashes
law a_git_package_is_its_repository_and_folder:
  for +url: String
  for +rev: String
  for +tag: String
  for +root: String
  for +nar: String
  for +vend: Bool
  for +other: String
  for +rev2: String
  for +tag2: String
  for +folder: String
  for +nar2: String
  for +vend2: Bool
  {R.same(M.Git{url, rev, tag, root, nar, vend}, M.Git{other, rev2, tag2, folder, nar2, vend2})
    == Bool.and(String.eq(url, other), String.eq(M.root.or(root), M.root.or(folder))) : Bool}

# LAW: and a hub package is never a git one
law a_hub_package_is_no_git_one:
  for +nv: String
  for +url: String
  for +rev: String
  for +tag: String
  for +root: String
  for +nar: String
  for +vend: Bool
  {Bool.or(R.same(M.Hub{nv}, M.Git{url, rev, tag, root, nar, vend}),
    R.same(M.Git{url, rev, tag, root, nar, vend}, M.Hub{nv})) == False{} : Bool}

# LAW: a key's line is there exactly when its package changes
law said_exactly_when_the_package_changes:
  for +file: String
  for +key: String
  for +was: M.Source
  for +now: M.Source
  {List.is_empty(&2, String, R.line(file, key, was, now, False{})) == R.same(was, now) : Bool}

# LAW: and it names the file, the key, what was there and what is there
law the_line_names_key_and_packages:
  for +file: String
  for +key: String
  for +was: M.Source
  for +now: M.Source
  for +other: {R.same(was, now) == False{} : Bool}
  {R.line(file, key, was, now, False{})
    == [file ++ ": " ++ key ++ " was " ++ R.shown(was) ++ ", now " ++ R.shown(now)] : List<&2, String>}

# LAW: every section of every ledger is asked, whatever stands around it
law every_section_is_asked:
  for +file: String
  for +wsh: List<&2, M.Dep>
  for +nsh: List<&2, M.Dep>
  for +was: List<&2, M.Dep>
  for +before: List<&2, M.Dep>
  for +dep: M.Dep
  for +behind: List<&2, M.Dep>
  {R.sections(file, wsh, nsh, was, List.append(&2, M.Dep, before, dep <> behind))
    == List.append(&2, String, R.sections(file, wsh, nsh, was, before),
      List.append(&2, String, R.section(file, wsh, nsh, was, dep), R.sections(file, wsh, nsh, was, behind)))
    : List<&2, String>}

# LAW: and every ledger
law every_ledger_is_asked:
  for +before: List<&2, R.Led>
  for +led: R.Led
  for +behind: List<&2, R.Led>
  for +wsh: List<&2, M.Dep>
  for +nsh: List<&2, M.Dep>
  {R.ledgers(List.append(&2, R.Led, before, led <> behind), wsh, nsh)
    == List.append(&2, String, R.ledgers(before, wsh, nsh),
      List.append(&2, String, R.ledgers([led], wsh, nsh), R.ledgers(behind, wsh, nsh))) : List<&2, String>}

# LAW: in a ledger with nothing shared, a key that was there is said exactly
# when the package under it changes
law a_lone_ledger_says_what_changed:
  for +file: String
  for +key: String
  for +hash: String
  for +entry: String
  for +source: M.Source
  for +was: List<&2, M.Dep>
  for +there: {Sh.has(was, key) == True{} : Bool}
  {List.is_empty(&2, String, R.section(file, [], [], was, M.Dep{key, hash, entry, source}))
    == R.same(M.source.dep(M.find(was, key)), source) : Bool}

# LAW: a key that was not there takes no package's place
law a_new_key_says_nothing:
  for +file: String
  for +key: String
  for +hash: String
  for +entry: String
  for +source: M.Source
  for +wsh: List<&2, M.Dep>
  for +nsh: List<&2, M.Dep>
  for +was: List<&2, M.Dep>
  for +new: {Sh.has(was, key) == False{} : Bool}
  {R.section(file, wsh, nsh, was, M.Dep{key, hash, entry, source}) == [] : List<&2, String>}

# LAW: a section there was is said exactly when what it stands for changes, the
# shared entry it takes among that, unless the entry's line tells of it
law a_section_is_said:
  for +file: String
  for +key: String
  for +wsh: List<&2, M.Dep>
  for +nsh: List<&2, M.Dep>
  for +was: M.Source
  for +now: M.Source
  {List.is_empty(&2, String, R.section.was(file, key, wsh, nsh, was, now))
    == Bool.or(
      R.followed(wsh, nsh, key, R.resolved(R.takes(wsh, key, was), wsh, key, was),
        R.resolved(R.takes(nsh, key, now), nsh, key, now)),
      R.same(R.resolved(R.takes(wsh, key, was), wsh, key, was), R.resolved(R.takes(nsh, key, now), nsh, key, now)))
    : Bool}

# LAW: and the entry's line is there whenever a section is left to it
law a_section_left_to_the_entry_has_its_line:
  for +wsh: List<&2, M.Dep>
  for +nsh: List<&2, M.Dep>
  for +key: String
  for +before: M.Source
  for +after: M.Source
  for +taken: String
  for +left: {R.followed(wsh, nsh, key, before, after) == True{} : Bool}
  {List.is_empty(&2, String,
    R.entry.at(Sh.has(wsh, key), key, R.shared(wsh, key), R.shared(nsh, key), taken)) == False{} : Bool}

# LAW: a section that took the shared entry and takes it still says nothing
law a_section_that_stays_shared_says_nothing:
  for +file: String
  for +key: String
  for +wsh: List<&2, M.Dep>
  for +nsh: List<&2, M.Dep>
  for +was: M.Source
  for +now: M.Source
  for +took: {R.takes(wsh, key, was) == True{} : Bool}
  for +takes: {R.takes(nsh, key, now) == True{} : Bool}
  for +there: {Sh.has(wsh, key) == True{} : Bool}
  for +still: {Sh.has(nsh, key) == True{} : Bool}
  {R.section.was(file, key, wsh, nsh, was, now) == [] : List<&2, String>}

# LAW: every shared entry is asked
law every_shared_entry_is_asked:
  for +wsh: List<&2, M.Dep>
  for +nsh: List<&2, M.Dep>
  for +before: List<&2, M.Dep>
  for +key: String
  for +hash: String
  for +entry: String
  for +source: M.Source
  for +behind: List<&2, M.Dep>
  for +ls: List<&2, R.Led>
  {R.entries(wsh, nsh, List.append(&2, M.Dep, before, M.Dep{key, hash, entry, source} <> behind), ls)
    == List.append(&2, String, R.entries(wsh, nsh, before, ls),
      List.append(&2, String,
        R.entry.at(Sh.has(wsh, key), key, R.shared(wsh, key), source, R.from(R.takers(ls, wsh, nsh, key))),
        R.entries(wsh, nsh, behind, ls))) : List<&2, String>}

# LAW: a shared entry there was is said exactly when its package changes, with
# who takes it
law a_shared_entry_is_said_when_it_changes:
  for +key: String
  for +was: M.Source
  for +now: M.Source
  for +taken: String
  for +other: {R.same(was, now) == False{} : Bool}
  {R.entry.at(True{}, key, was, now, taken)
    == ["ez.toml: the workspace's " ++ key ++ " was " ++ R.shown(was) ++ ", now " ++ R.shown(now) ++ taken]
    : List<&2, String>}

# LAW: and one of the same package says nothing
law a_shared_entry_of_one_package_says_nothing:
  for +key: String
  for +was: M.Source
  for +now: M.Source
  for +taken: String
  for +one: {R.same(was, now) == True{} : Bool}
  {R.entry.at(True{}, key, was, now, taken) == [] : List<&2, String>}

# LAW: every ledger is asked whether it takes a shared entry
law every_taker_is_asked:
  for +before: List<&2, R.Led>
  for +led: R.Led
  for +behind: List<&2, R.Led>
  for +wsh: List<&2, M.Dep>
  for +nsh: List<&2, M.Dep>
  for +key: String
  {R.takers(List.append(&2, R.Led, before, led <> behind), wsh, nsh, key)
    == List.append(&2, String, R.takers(before, wsh, nsh, key),
      List.append(&2, String, R.takers([led], wsh, nsh, key), R.takers(behind, wsh, nsh, key))) : List<&2, String>}

# LAW: a plan that goes through is followed by the lines, and nothing else of it
# changes
law the_lines_come_after_the_plan:
  for +es: List<&2, P.Effect>
  for +lines: List<&2, String>
  {R.told(P.Plan{es, P.Success{}}, lines)
    == P.Plan{List.append(&2, P.Effect, es, R.says(lines)), P.Success{}} : P.Plan}

# LAW: and one that refuses says none of them
law a_refused_plan_says_nothing:
  for +es: List<&2, P.Effect>
  for +why: String
  for +lines: List<&2, String>
  {R.told(P.Plan{es, P.Refused{why}}, lines) == P.Plan{es, P.Refused{why}} : P.Plan}

# LAW: an add says the lines of the ledgers as they were and as its plan leaves
# them
law an_add_says_what_it_replaced:
  for +ws: Rel.Ws
  for +own: String
  for +es: List<&2, P.Effect>
  for +outcome: P.Outcome
  {R.rekeyed(ws, own, P.Plan{es, outcome})
    == R.told(P.Plan{es, outcome}, R.lines(R.leds(ws, own, es))) : P.Plan}

# LAW: a lone ledger is read before and after: as it was when the plan writes
# none, and otherwise as the plan writes it
law a_lone_ledger_is_read_before_and_after:
  for +own: String
  for +es: List<&2, P.Effect>
  {R.leds(Rel.Own{}, own, es)
    == [R.Led{"", own, Fold.written.or(Fold.wrote(es, "ez.toml", "ez.toml", Fold.Wrote{False{}, ""}), own)}]
    : List<&2, R.Led>}

# LAW: and of a workspace every ledger is
law every_ledger_is_read:
  for +before: List<&2, Fold.Both>
  for +both: Fold.Both
  for +behind: List<&2, Fold.Both>
  {R.seen(List.append(&2, Fold.Both, before, both <> behind))
    == List.append(&2, R.Led, R.seen(before), R.seen(both <> behind)) : List<&2, R.Led>}

# LAW: the lines are those of the shared entries the root has, and then those of
# every ledger's sections
law every_line_is_looked_for:
  for +dir: String
  for +was: String
  for +now: String
  for +tl: List<&2, R.Led>
  {R.lines(R.Led{dir, was, now} <> tl)
    == List.append(&2, String,
      R.entries(J.deps.at("", W.shared.of(was)), J.deps.at("", W.shared.of(now)),
        J.deps.at("", W.shared.of(now)), R.Led{dir, was, now} <> tl),
      R.ledgers(R.Led{dir, was, now} <> tl, J.deps.at("", W.shared.of(was)), J.deps.at("", W.shared.of(now))))
    : List<&2, String>}

# LAW: and every line is said
law every_line_is_said:
  for +before: List<&2, String>
  for +line: String
  for +behind: List<&2, String>
  {R.says(List.append(&2, String, before, line <> behind))
    == List.append(&2, P.Effect, R.says(before), P.Say{line} <> R.says(behind)) : List<&2, P.Effect>}

# LAW: in a workspace the ledgers read are those of the root's `[workspace]`
# table, each beside what the plan writes there
law a_workspace_is_read_by_its_table:
  for +at: String
  for +rel: List<&2, String>
  for +book: Book.Book
  for +fs: List<&2, J.Found>
  for +listing: LW.Listing
  for +lock: String
  for +own: String
  for +es: List<&2, P.Effect>
  {R.leds(Rel.Inside{Rel.Rooted{at, rel, book, fs, listing, lock}}, own, es)
    == R.spec.leds(W.spec.of(Book.text(book)), book, fs, Fold.Run{at, W.segs.text(rel)}, es) : List<&2, R.Led>}

# LAW: which are the root and every member, as the workspace writes them
law a_workspace_table_names_its_ledgers:
  for +spec: W.Spec
  for +book: Book.Book
  for +fs: List<&2, J.Found>
  for +run: Fold.Run
  for +es: List<&2, P.Effect>
  {R.spec.leds(W.Root{spec}, book, fs, run, es) == R.seen(Fold.both(run, Fold.leds(spec, book, fs), es))
    : List<&2, R.Led>}
