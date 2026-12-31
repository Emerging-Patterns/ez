# nothing in a workspace is passed over: each ledger is read, written out,
# joined, folded back and judged, in its place, and so is each of its
# sections; each shared entry is brought up to the plan and, when it moved,
# named.
import Base
import ../src/ledger/manifest.bend as M
import ../src/ledger/render.bend as Rend
import ../src/ws/shared.bend as Sh
import ../src/ws/workspace.bend as W
import ../src/ws/joint.bend as J
import ../src/ws/folded.bend as Fold
import ../src/lock/book.bend as Book
import ../src/lock/plan.bend as LP
import ../src/ws/doctor.bend as Doc
import ../src/doctor/plan.bend as DP

# LAW: every listed ez.toml is looked at as a member's or not, in its place
law every_member_ledger:
  for +at: String
  for +book: Book.Book
  for +tl: List<&2, J.Found>
  for +dirs: List<&2, List<&2, String>>
  {Fold.leds.members(J.Found{at, book} <> tl, dirs)
    == Fold.led.at(W.ledger.of(at, Book.text(book)), dirs, book, Fold.leds.members(tl, dirs)) : List<&2, Fold.Led>}

# LAW: every listed ez.toml is written out, in its place
law every_ledger_written_out:
  for +at: String
  for +book: Book.Book
  for +tl: List<&2, J.Found>
  for +shared: List<&2, M.Dep>
  for +dirs: List<&2, List<&2, String>>
  {Fold.plain.found(J.Found{at, book} <> tl, shared, dirs)
    == J.Found{at, Fold.plain.at(W.ledger.of(at, Book.text(book)), shared, dirs, book)}
      <> Fold.plain.found(tl, shared, dirs) : List<&2, J.Found>}

# LAW: every member is joined with its shared sections written out
law every_member_joined:
  for +dir: List<&2, String>
  for +mm: M.Manifest
  for +tl: List<&2, J.Member>
  for +shared: List<&2, M.Dep>
  {J.shared.members(shared, J.Member{dir, mm} <> tl)
    == J.Member{dir, Sh.out.manifest(shared, W.segs.text(dir), mm)} <> J.shared.members(shared, tl)
        : List<&2, J.Member>}

# LAW: every declaration of a ledger is said by it
law every_declaration_said:
  for +at: String
  for +d: M.Dep
  for +tl: List<&2, M.Dep>
  {J.said.of(at, d <> tl) == J.Said{at, d} <> J.said.of(at, tl) : List<&2, J.Said>}

# LAW: every member's declarations are said, each read from its directory
law every_member_said:
  for +dir: List<&2, String>
  for +name: String
  for +entry: String
  for +bin: String
  for +hub: String
  for +pubas: String
  for +pubver: String
  for +ds: List<&2, M.Dep>
  for +ts: List<&2, M.Cli>
  for +tl: List<&2, J.Member>
  {J.said.members(J.Member{dir, M.Manifest{name, entry, bin, hub, pubas, pubver, ds, ts}} <> tl)
    == List.append(&2, J.Said, J.said.of(J.ledger.path(dir), J.deps.at(W.segs.text(dir), ds)), J.said.members(tl))
    : List<&2, J.Said>}

# LAW: the ledger that first declares a name is looked for past one that does not
law first_declarer_looked_for:
  for +at: String
  for +d: M.Dep
  for +tl: List<&2, J.Said>
  for +name: String
  for +no: {String.eq(M.dep.name(d), name) == False{} : Bool}
  {J.said.first(J.Said{at, d} <> tl, name) == J.said.first(tl, name) : String}

# LAW: every declaration after one that agrees is compared too
law later_declaration_compared:
  for +at: String
  for +d: M.Dep
  for +tl: List<&2, J.Said>
  for +all: List<&2, M.Dep>
  for +ok: {J.dep.eq(d, M.find(all, M.dep.name(d))) == True{} : Bool}
  {J.said.odd(J.Said{at, d} <> tl, all) == J.said.odd(tl, all) : String}

# LAW: a ledger takes a shared entry when its first section does or a later one
law every_section_looked_at:
  for +d: M.Dep
  for +tl: List<&2, M.Dep>
  for +name: String
  {J.takes(d <> tl, name) == Bool.or(Bool.and(String.eq(M.dep.name(d), name), Sh.bare(d)), J.takes(tl, name)) : Bool}

# LAW: a member that takes an entry is among its takers, ahead of the later ones
law taker_listed:
  for +dir: List<&2, String>
  for +mm: M.Manifest
  for +tl: List<&2, J.Member>
  for +name: String
  for +yes: {J.takes(J.deps.of(mm), name) == True{} : Bool}
  {J.users(J.Member{dir, mm} <> tl, name) == J.ledger.at(dir) <> J.users(tl, name) : List<&2, String>}

# LAW: and one that does not leaves the takers to the later ones
law other_member_passed:
  for +dir: List<&2, String>
  for +mm: M.Manifest
  for +tl: List<&2, J.Member>
  for +name: String
  for +no: {J.takes(J.deps.of(mm), name) == False{} : Bool}
  {J.users(J.Member{dir, mm} <> tl, name) == J.users(tl, name) : List<&2, String>}

# LAW: every section of a ledger is folded back, in its place
law every_section_folded:
  for +was: List<&2, M.Dep>
  for +shared: List<&2, M.Dep>
  for +dir: String
  for +own: Bool
  for +key: String
  for +d: M.Dep
  for +tl: List<&2, M.Dep>
  {Fold.fold.deps(was, shared, dir, own, key, d <> tl)
    == Fold.fold.dep(was, shared, dir, own, key, d) <> Fold.fold.deps(was, shared, dir, own, key, tl) : List<&2, M.Dep>}

# LAW: a section whose key is not shared leaves the reason to the ones after it
law every_section_judged:
  for +d: M.Dep
  for +tl: List<&2, M.Dep>
  for +shared: List<&2, M.Dep>
  for +dir: String
  for +no: {Sh.has(shared, M.dep.name(d)) == False{} : Bool}
  {Fold.odd(d <> tl, shared, dir) == Fold.odd(tl, shared, dir) : String}

# LAW: the reason a ledger cannot be left as folded is the first one's, or else the rest's
law every_ledger_judged:
  for +dir: String
  for +moved: Bool
  for +text: String
  for +here: String
  for +tl: List<&2, Fold.Folded>
  {Fold.why(Fold.Folded{dir, moved, text, here} <> tl) == Sh.first(here, Fold.why(tl)) : String}

# LAW: every ledger is folded back, in its place
law every_ledger_folded:
  for +b: Fold.Both
  for +tl: List<&2, Fold.Both>
  for +shared: List<&2, M.Dep>
  for +spec: W.Spec
  for +kept: Bool
  for +run: Fold.Run
  for +key: String
  {Fold.fold.all(b <> tl, shared, spec, kept, run, key)
    == Fold.fold.one(b, shared, spec, kept, run, key) <> Fold.fold.all(tl, shared, spec, kept, run, key)
    : List<&2, Fold.Folded>}

# LAW: every ledger stands beside what the plan puts there
law every_ledger_beside:
  for +run: Fold.Run
  for +led: Fold.Led
  for +tl: List<&2, Fold.Led>
  for +es: List<&2, LP.Effect>
  {Fold.both(run, led <> tl, es) == Fold.both.one(run, led, es) <> Fold.both(run, tl, es) : List<&2, Fold.Both>}

# LAW: what the plan puts at a path is read off every effect, a later write over an earlier one
law last_write_wins:
  for +e: LP.Effect
  for +tl: List<&2, LP.Effect>
  for +a: String
  for +b: String
  for +was: Fold.Wrote
  {Fold.wrote(e <> tl, a, b, was) == Fold.wrote(tl, a, b, Fold.wrote.effect(e, a, b, was)) : Fold.Wrote}

# LAW: every shared entry is brought up to what the plan says, in its place
law every_entry_after:
  for +d: M.Dep
  for +tl: List<&2, M.Dep>
  for +run: Fold.Run
  for +bs: List<&2, Fold.Both>
  {Fold.entries.after(d <> tl, run, bs)
      == Fold.entry.after(d, run, bs) <> Fold.entries.after(tl, run, bs) : List<&2, M.Dep>}

# LAW: and every ledger's section of that key is looked at
law every_section_read_for_entry:
  for +dir: String
  for +book: Book.Book
  for +wr: Fold.Wrote
  for +tl: List<&2, Fold.Both>
  for +run: Fold.Run
  for +own: Bool
  for +entry: M.Dep
  {Fold.moved.all(Fold.Both{dir, book, wr} <> tl, run, own, entry)
    == Fold.moved.if(Bool.not(Bool.xor(Fold.here(run, dir), own)), wr, dir,
      J.takes(Fold.deps(Book.text(book)), M.dep.name(entry)), Fold.here(run, dir), entry,
      Fold.moved.all(tl, run, own, entry)) : List<&2, M.Dep>}

# LAW: an entry written otherwise after the plan is named, ahead of the later ones
law moved_entry_named:
  for +d: M.Dep
  for +tl: List<&2, M.Dep>
  for +now: List<&2, M.Dep>
  for +off: {String.eq(Rend.dep(d), Rend.dep(M.find(now, M.dep.name(d)))) == False{} : Bool}
  {Fold.names.moved(d <> tl, now) == M.dep.name(d) <> Fold.names.moved(tl, now) : List<&2, String>}

# LAW: and one written as it was is not
law kept_entry_not_named:
  for +d: M.Dep
  for +tl: List<&2, M.Dep>
  for +now: List<&2, M.Dep>
  for +same: {String.eq(Rend.dep(d), Rend.dep(M.find(now, M.dep.name(d)))) == True{} : Bool}
  {Fold.names.moved(d <> tl, now) == Fold.names.moved(tl, now) : List<&2, String>}

# LAW: doctor notes every entry nothing takes
law every_unused_noted:
  for +name: String
  for +tl: List<&2, String>
  {Doc.unused.notes(name <> tl)
    == DP.Note{False{}, String.append("workspace: ",
        String.append(name, " is shared in ez.toml, and no package takes it"))}
      <> Doc.unused.notes(tl) : List<&2, DP.Note>}

# LAW: an entry there was not before is named, ahead of the later ones
law new_entry_named:
  for +was: List<&2, M.Dep>
  for +d: M.Dep
  for +tl: List<&2, M.Dep>
  for +new: {Sh.has(was, M.dep.name(d)) == False{} : Bool}
  {Fold.names.new(was, d <> tl) == M.dep.name(d) <> Fold.names.new(was, tl) : List<&2, String>}

# LAW: and one there was is not
law old_entry_not_named:
  for +was: List<&2, M.Dep>
  for +d: M.Dep
  for +tl: List<&2, M.Dep>
  for +old: {Sh.has(was, M.dep.name(d)) == True{} : Bool}
  {Fold.names.new(was, d <> tl) == Fold.names.new(was, tl) : List<&2, String>}

# LAW: the command's own ledger is looked for among them all
law own_ledger_looked_for:
  for +dir: String
  for +book: Book.Book
  for +wr: Fold.Wrote
  for +tl: List<&2, Fold.Both>
  for +run: Fold.Run
  {Fold.own.deps(Fold.Both{dir, book, wr} <> tl, run)
    == Fold.own.pick(Fold.here(run, dir), Fold.deps(Fold.written.or(wr, Book.text(book))), Fold.own.deps(tl, run))
    : List<&2, M.Dep>}

# LAW: the key a package was recorded under is looked for in every section
law recorded_key_looked_for:
  for +d: M.Dep
  for +tl: List<&2, M.Dep>
  for +recs: List<&2, M.Dep>
  for +hash: String
  {Fold.key.of(d <> tl, recs, hash)
    == Sh.first(Bool.pick(String, String.eq(M.dep.hash(M.find(recs, M.dep.name(d))), hash), M.dep.name(d), ""),
      Fold.key.of(tl, recs, hash)) : String}

# LAW: a line is compared with every one of the dropped tables
law every_line_compared:
  for +head: String
  for +tl: List<&2, String>
  for +line: String
  {Fold.line.among(head <> tl, line) == Bool.or(String.eq(head, line), Fold.line.among(tl, line)) : Bool}

# LAW: a shared name is looked for in every ledger as folded
law every_ledger_asked:
  for +dir: String
  for +moved: Bool
  for +text: String
  for +why: String
  for +tl: List<&2, Fold.Folded>
  for +name: String
  {Fold.listed(Fold.Folded{dir, moved, text, why} <> tl, name)
    == Bool.or(Sh.has(Fold.deps(text), name), Fold.listed(tl, name)) : Bool}
