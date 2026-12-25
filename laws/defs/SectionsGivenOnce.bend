# whether each name of a ledger is given one section, as TOML requires
import Base
import ../../src/ledger/manifest.bend as M

# whether no dependency of a list has a name. Law vocabulary: ez never calls
# these.
def deps.miss(ds: List<&2, M.Dep>, +name: String) -> Bool:
  match ds:
    case []:
      True{}
    case hd <> tl:
      rest = deps.miss(tl, name)
      Bool.and(Bool.not(String.eq(name, M.dep.name(hd))), rest)

# whether no two dependencies share a name
def deps.once(ds: List<&2, M.Dep>) -> Bool:
  match ds:
    case []:
      True{}
    case hd <> +tl:
      rest = deps.once(tl)
      Bool.and(deps.miss(tl, M.dep.name(hd)), rest)

# whether no tool of a list has a name
def tools.miss(ts: List<&2, M.Cli>, +name: String) -> Bool:
  match ts:
    case []:
      True{}
    case hd <> tl:
      rest = tools.miss(tl, name)
      Bool.and(Bool.not(String.eq(name, M.tool.name(hd))), rest)

# whether no two tools share a name
def tools.once(ts: List<&2, M.Cli>) -> Bool:
  match ts:
    case []:
      True{}
    case hd <> +tl:
      rest = tools.once(tl)
      Bool.and(tools.miss(tl, M.tool.name(hd)), rest)

# whether a ledger that was read names each dependency once and each tool
# once. One that was not read names nothing.
def once(led: M.Read) -> Bool:
  match led:
    case M.Bad{_why}:
      True{}
    case M.Good{mm}:
      M.Manifest{_n, _e, _b, _h, _pa, _pv, ds, ts} = mm
      Bool.and(deps.once(ds), tools.once(ts))

# laws/LockPinsReadBack.bend's premise for a law about whatever text is on
# disk: every ez.toml that parses gives each name one section. eztoml refuses
# a document with a repeated table or key (eztoml's
# laws/DefinesEachTableOnce.bend), so this holds of every text, and is taken
# from there, not proved here.
def GivenOnce() -> Type:
  @text:String -> {once(M.parse(text)) == True{} : Bool}
