# ReadsBack: a ledger ez writes to ez.toml parses back as itself, the premise
# eztoml's round trip gives
import Base
import ../../src/ledger/manifest.bend as M
import ../../src/ledger/render.bend as Rend

# whether a dependency's section can be written: every name and value is
# clean, and a git source names its repo and its root. Unlike
# `Rend.dep.ok` it asks for no hash, since a section that says what was asked
# for has none. Law vocabulary: ez never calls these.
def dep.sound(dep: M.Dep) -> Bool:
  M.Dep{+name, +hash, +entry, src} = dep
  Bool.and(Bool.and(Rend.clean(name), Rend.clean(hash)), Bool.and(Rend.clean(entry), Rend.source.ok(src)))

# whether every dependency's can
def deps.sound(ds: List<&2, M.Dep>) -> Bool:
  match ds:
    case []:
      True{}
    case hd <> tl:
      rest = deps.sound(tl)
      Bool.and(dep.sound(hd), rest)

# whether a ledger's text can say what the ledger does
def sound(mm: M.Manifest) -> Bool:
  M.Manifest{+name, +entry, +bin, +hub, +pubas, +pubver, ds, ts} = mm
  Bool.and(Bool.and(Bool.and(Rend.clean(name), Rend.clean(entry)), Bool.and(Rend.clean(bin), Rend.clean(hub))),
    Bool.and(Bool.and(Rend.clean(pubas), Rend.clean(pubver)), Bool.and(deps.sound(ds), Rend.tools.ok(ts))))

# laws/WrittenLedgerReadsBack.bend, as the premise a law takes when it is
# about the file a ledger is written to: that ledger, when it is sound,
# parses back from the text `Rend.show` writes as itself. `Rend.show` is
# eztoml's `render` of the document ez assembles (`Rend.text`), and `M.parse`
# reads through eztoml's `parse`, so this rests on eztoml's round trip
# (eztoml's laws/RenderThenParse.bend) and is trusted in src/toml/toml.bend,
# not proved here. A law that takes it holds of the file's bytes wherever the
# round trip does.
#
# It is about the one ledger the law writes, not every ledger. eztoml refuses
# a text that gives a name two sections, so no such ledger reads back, and a
# premise that said every ledger does would contradict `GivenOnce`
# (laws/defs/SectionsGivenOnce.bend), which these laws take beside it.
def ReadsBack(+mm: M.Manifest) -> Type:
  {sound(mm) == True{} : Bool} -> {M.parse(Rend.show(mm)) == M.Good{mm} : M.Read}
