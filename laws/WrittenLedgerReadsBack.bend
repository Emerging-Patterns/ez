# Every ledger ez writes is one `Rend.renderable` accepts, and the files it
# writes for it read back as that ledger: ez.toml, which says what was asked
# for (laws/WrittenLedgerIsAsks.bend), beside the lock made from it, which
# says what that resolved to. So a command that writes a ledger and one that
# reads it afterwards work from the same pins.
#
# This guarantee is proved relative to eztoml's round trip (trusted in
# src/toml/toml.bend). laws/defs/LedgerReadsBackPremise.bend states it as a
# premise, `ReadsBack`: the ledger written, when its text can say what it
# does, parses back from the text `Rend.show` writes as itself. `Rend.show` is
# eztoml's `render` of the document ez assembles (`Rend.text`) and `M.parse`
# reads through eztoml's `parse`, so the premise is eztoml's round trip,
# proved in eztoml v0.9.0, and ez's gate does not re-check it. That a name is
# given one section is the other premise, `GivenOnce`, which eztoml proves of
# every document it parses. What ez proves is the rest: a ledger written as
# its asks, beside the lock's record of its pins, is the ledger again, for
# every ledger ez writes (`asks_read_back`, `asks_read_back_on_disk`). Every
# command that writes ez.toml refuses a ledger that is not renderable, with
# no effect (laws/RefusalWritesNothing.bend), and writes one that reads back
# as the model its laws are stated over: `ez init` the package and entry it
# was given (`init_ledger_reads_back`), `ez add` the ledger with the
# dependency added (`add_ledger_reads_back`, `add_named_reads_back`), `ez
# remove` the ledger with it dropped (`remove_ledger_reads_back`), and `ez
# lock --upgrade` the ledger it moved to (`upgrade_reads_back`).
# `renderable` refuses a name or value holding `"`, `\` or a control
# character other than a tab (laws/UnwritableValueRefused.bend), a
# dependency with no hash, and a git source that names no repo or no root. A
# ledger written before ez used eztoml 0.4 reads to the same model:
# `src/toml/toml.bend` passes over the tables a dotted header implies, and
# `tests/toml.bend` reads an old ledger and lock and their new forms to the
# same sections.
import Base
import ../src/ledger/manifest.bend as M
import ../src/ledger/render.bend as Rend
import ../src/lock/plan.bend as P
import ../src/lock/world.bend as W
import ../src/lock/book.bend as Book
import ../src/lock/asks.bend as Asks
import ../src/add/world.bend as A
import ../src/add/plan.bend as AP
import ../src/add/hub.bend as H
import ../src/init/plan.bend as IP
import ../src/remove/plan.bend as RP
import ./defs/LedgerReadsBackPremise.bend as D1
import ./defs/LockInputs.bend as D2
import ./defs/SectionsGivenOnce.bend as D3
import ./defs/WorldAfterLock.bend as D4

# LAW: a ledger's asks, beside the pins a command holds for it, are that
# ledger: what `ez add` and `ez remove` hand the lock they make reads as the
# ledger they planned
law asks_read_back:
  for +was: List<&2, M.Dep>
  for +mm: M.Manifest
  for +fit: {Rend.renderable(mm) == True{} : Bool}
  for +once: {D3.once(M.Good{mm}) == True{} : Bool}
  for rb: D1.ReadsBack(Asks.ledger(was, mm))
  {Book.read(Asks.book(Asks.show(was, mm), mm)) == M.Good{mm} : M.Read}

# LAW: and beside the lock's own tables for it, which is what the next
# command finds on disk
law asks_read_back_on_disk:
  for +was: List<&2, M.Dep>
  for +mm: M.Manifest
  for +fit: {Rend.renderable(mm) == True{} : Bool}
  for rb: D1.ReadsBack(Asks.ledger(was, mm))
  for on: D3.GivenOnce()
  {Book.read(Book.Book{Asks.show(was, mm), "", D4.pins.back(M.Good{mm})}) == M.Good{mm} : M.Read}

# LAW: the ledger `ez add` writes reads back as the one it planned. A ledger
# that could not be written so that it reads back is refused, with no effect.
law add_ledger_reads_back:
  for +w: A.World
  for +m: M.Manifest
  for +good: {A.read(w) == M.Good{m} : M.Read}
  for +ok: {AP.refuses(w) == False{} : Bool}
  for +text: String
  for put: {P.put.plan(AP.plan(w), "ez.toml") == P.Put{text} : P.Wrote}
  for rb: D1.ReadsBack(Asks.ledger(AP.asks(w), Rend.add.keep(m, AP.added(w))))
  for on: D3.GivenOnce()
  {Book.read(Book.Book{text, "", D4.pins.back(M.Good{Rend.add.keep(m, AP.added(w))})})
    == M.Good{Rend.add.keep(m, AP.added(w))} : M.Read}

# LAW: a ledger that could not be written so that it reads back is refused
law add_named_refuses_unrenderable:
  for +w: A.World
  for bad: {Rend.renderable(Rend.add.keep(A.manifest.of(A.read(w)), H.added(w)))
    == False{} : Bool}
  {H.refuses(w) == True{} : Bool}

# LAW: and that ledger reads back as itself
law add_named_reads_back:
  for +w: A.World
  for +m: M.Manifest
  for +good: {A.read(w) == M.Good{m} : M.Read}
  for +ok: {H.refuses(w) == False{} : Bool}
  for +text: String
  for put: {P.put.plan(H.plan(w), "ez.toml") == P.Put{text} : P.Wrote}
  for rb: D1.ReadsBack(Asks.ledger(Asks.written(A.ledger(w)), Rend.add.keep(m, H.added(w))))
  for on: D3.GivenOnce()
  {Book.read(Book.Book{text, "", D4.pins.back(M.Good{Rend.add.keep(m, H.added(w))})})
    == M.Good{Rend.add.keep(m, H.added(w))} : M.Read}

# LAW: the ledger `ez init` writes reads back as the one it made: the package
# and entry asked for, or `app` and `main.bend`, and nothing else. A name or
# entry the ledger cannot carry is refused, with no effect, rather than
# written as a file that reads back as something else.
law init_ledger_reads_back:
  for +n: String
  for +e: String
  for +d: String
  for led: Maybe<&2, String>
  for ig: Maybe<&2, String>
  for mn: Maybe<&2, String>
  for lb: Maybe<&2, String>
  for +text: String
  for put: {P.put.plan(IP.plan(IP.World{n, e, d, led, ig, mn, lb}), "ez.toml") == P.Put{text} : P.Wrote}
  for rb: D1.ReadsBack(IP.model(IP.name.or(n), IP.entry.or(e)))
  {Book.read(Book.alone(text)) == M.Good{IP.model(IP.name.or(n), IP.entry.or(e))} : M.Read}

# LAW: and the ledger it writes there reads back as the ledger `Rend.remove`
# gave. A ledger that, with the dependency dropped, could not be written so
# that it reads back is refused, with no effect.
law remove_ledger_reads_back:
  for +name: String
  for +s: Book.Book
  for +ignore: String
  for +m: M.Manifest
  for +text: String
  for +good: {M.Good{m} == Book.read(s) : M.Read}
  for +ok: {RP.refuses(RP.World{name, Some{s}, ignore}) == False{} : Bool}
  for put: {P.put.plan(RP.plan(RP.World{name, Some{s}, ignore}), "ez.toml") == P.Put{text}
    : P.Wrote}
  for rb: D1.ReadsBack(Asks.ledger(Asks.written(Some{s}), Rend.remove(m, name)))
  for on: D3.GivenOnce()
  {Book.read(Book.Book{text, "", D4.pins.back(M.Good{Rend.remove(m, name)})}) == M.Good{Rend.remove(m, name)}
    : M.Read}

# LAW: and the ledger `ez lock --upgrade` writes reads back as the one it
# moved to
law upgrade_reads_back:
  for +w: W.World
  for +mm: M.Manifest
  for +text: String
  for +ok: {P.refuses(w) == False{} : Bool}
  for +made: {P.ledger.next(w) == M.Good{mm} : M.Read}
  for put: {P.put(w, "ez.toml") == P.Put{text} : P.Wrote}
  for +miss: {D4.found.miss(D2.found(w), "ez.toml") == True{} : Bool}
  for rb: D1.ReadsBack(Asks.ledger(Asks.written(W.ledger.of(w)), mm))
  for on: D3.GivenOnce()
  {Book.read(Book.Book{text, "", D4.pins.back(M.Good{mm})}) == M.Good{mm} : M.Read}
