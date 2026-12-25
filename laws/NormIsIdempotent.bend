# Normalising a path that is normalised already changes nothing, and so does
# reading, from the lock's own directory, a source that another directory
# has read. So two spellings of one path that normalise the same compare
# equal however often each was normalised.
#
# This is internal, not interface: laws/RootLockAnswersMembers.bend rests on
# it.
import Base
import ../src/pkg/path.bend as Path

# LAW: normalising twice is normalising once
law norm_twice:
  for +path: String
  {Path.norm(Path.norm(path)) == Path.norm(path) : String}

# LAW: a source a directory has read is read the same from no directory
law anchor_settled:
  for +here: String
  for +path: String
  {Path.anchor("", Path.anchor(here, path)) == Path.anchor(here, path) : String}
