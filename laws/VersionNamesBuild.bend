# `ez --version`, or `ez -V`, prints which ez this is and exits 0, and `ez
# doctor` opens its report with the same: the release, then, when the build
# has one, the short commit it was built from in parentheses.
#
# The form of the version is proved for every release and commit
# (`version_release`, `version_commit`). A line Shake reads as a request for
# the version shows the text Shake answers it with, on a line of its own
# (`version_shown`), and exits 0 (laws/ExitStatusSaysFailure.bend). That the
# text is ez's name and the version `L.spec` gives it, and that `--version`
# and `-V` are read so before any command, are shake's (its
# laws/VersionOfNamesRelease.bend and laws/VersionWordAsksForVersion.bend),
# trusted in src/ez/line.bend. The report opens with ez's own line whatever
# doctor finds, in a project of its own and at a workspace root
# (`doctor_opens_with_version`), and that line is never a problem
# (`version_is_no_problem`). That the release and the commit are the ones the
# build came from is trusted in src/ez/version.bend.
import Base
import shake@0.10.0.0/main.bend as Shake
import ../src/ez/version.bend as V
import ../src/ez/line.bend as L
import ../src/lock/plan.bend as P
import ../src/doctor/world.bend as DW
import ../src/doctor/plan.bend as DP
import ../src/ws/doctor.bend as Doc

# the line an effect says, if it says one
def said.by(effect: P.Effect) -> Maybe<&2, String>:
  match effect:
    case P.Say{text}:
      Some{text}
    case _:
      None{}

# the line a plan's first effect says
def opens(pl: P.Plan) -> Maybe<&2, String>:
  P.Plan{es, _outcome} = pl
  match es:
    case []:
      None{}
    case hd <> _tl:
      said.by(hd)

# LAW: a build with no commit names the release alone
law version_release:
  for +rel: String
  for +rev: String
  for none: {String.is_empty(rev) == True{} : Bool}
  {V.at(rel, rev) == rel : String}

# LAW: a build with a commit names the release, then the commit in
# parentheses
law version_commit:
  for +rel: String
  for +rev: String
  for some: {String.is_empty(rev) == False{} : Bool}
  {V.at(rel, rev) == rel ++ " (" ++ rev ++ ")" : String}

# LAW: a request for the version shows what Shake answers it with, on a line
# of its own
law version_shown:
  for +app: Shake.Cli
  for +e: Shake.ParseErr
  for +text: String
  for no: {Shake.help_path(e) == None{} : Maybe<&2, List<&2, String>>}
  for asks: {Shake.version_of(app, e) == Some{text} : Maybe<&2, String>}
  {L.line(app, Fail{e}) == L.Shows{text ++ "\n"} : L.Line}

# LAW: doctor's report opens with the ez that made it, whatever it found, in
# a project of its own and at a workspace root
law doctor_opens_with_version:
  for back: Doc.Back
  for +world: DW.World
  {opens(Doc.plan(back, world)) == Some{"ez: ez " ++ V.text()} : Maybe<&2, String>}

# LAW: and that line fails nothing: the toolchain is wrong exactly when one
# of the programs ez runs is
law version_is_no_problem:
  for +cc: String
  for +rs: List<&2, DW.Reply>
  {DP.wrong(DP.toolchain(cc, rs)) == DP.wrong(DP.probes(DP.programs(cc), rs)) : Bool}
