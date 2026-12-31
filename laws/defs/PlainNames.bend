# plain directory names, as a path splits into them
import Base
import ../../src/check/str.bend as S

# a component that names something: not empty, not `.` and not `..`
def name(+part: String) -> Bool:
  Bool.and(Bool.not(Bool.or(String.is_empty(part), String.eq(part, "."))), Bool.not(String.eq(part, "..")))

# whether every component of a list names something
def names(ps: List<&2, String>) -> Bool:
  match ps:
    case []:
      True{}
    case h <> t:
      rest = names(t)
      Bool.and(name(h), rest)

# whether a directory is written with names alone, as a member's is
def plain(+dir: String) -> Bool:
  names(String.split(dir, '/'))
