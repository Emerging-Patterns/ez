# proofs of laws/VersionNamesBuild.bend
import Base
import shake@0.10.0.0/main.bend as Shake
import ../src/ez/version.bend as V
import ../src/ez/line.bend as L
import ../src/ws/doctor.bend as Doc
import ../laws/VersionNamesBuild.bend as Laws

def Laws.version_release(rel, rev, none):
  %Equal.sym(Bool, String.is_empty(rev), True{}, none)
    : {Bool.pick(String, _, rel, rel ++ " (" ++ rev ++ ")") == rel : String}
  {==}

def Laws.version_commit(rel, rev, some):
  %Equal.sym(Bool, String.is_empty(rev), False{}, some)
    : {Bool.pick(String, _, rel, rel ++ " (" ++ rev ++ ")") == rel ++ " (" ++ rev ++ ")" : String}
  {==}

def Laws.version_shown(app, e, text, no, asks):
  %Equal.sym(Maybe<&2, List<&2, String>>, Shake.help_path(e), None{}, no)
    : {L.line.err(_, app, e) == L.Shows{text ++ "\n"} : L.Line}
  %Equal.sym(Maybe<&2, String>, Shake.version_of(app, e), Some{text}, asks)
    : {L.line.refused(_, app, e) == L.Shows{text ++ "\n"} : L.Line}
  {==}

def Laws.doctor_opens_with_version(back, _world):
  match back:
    case Doc.Alone{}:
      {==}
    case Doc.Back{_book, _found, _why}:
      {==}

def Laws.version_is_no_problem(_cc, _rs):
  {==}
