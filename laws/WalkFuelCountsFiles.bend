# While a package is walked from disk, the count its fuel is taken from is
# always the count of every file read so far: `K.walk.fuel` of them, whatever
# was read, in whatever order, and whether a file was there or not.
#
# This is internal behavior, not interface. The walk stops at each file it
# needs and is taken up again once the file is read, and each time it takes
# fuel for every line of every file it holds. The count is carried from read
# to read rather than taken again, so the walk of a large package does not
# read all of it once for each of its files. If the carried count fell short,
# a package would be refused for having too many files.
import Base
import ../src/pkg/pkg.bend as K

# the files a walk has been given
def files(tree: K.Tree) -> List<&2, K.Source>:
  match tree:
    case K.Tree{_whole, fs, _gone}:
      fs

# LAW: what one read answers is counted as it is added
law read_counted:
  for got: Maybe<&2, String>
  for tree: K.Tree
  for at: String
  {K.lines.add(got, K.walk.fuel(files(tree))) == K.walk.fuel(files(K.tree.add(got, tree, at))) : Nat}

# LAW: a text's count is the number of lines it splits into
law lines_counted:
  for text: String
  {K.line.count(text) == List.length(&2, String, String.lines(text)) : Nat}

# LAW: a walk of a checkout is the walk under the fuel of all its files,
# although it counts only the files it needs
law fuel_as_needed:
  for +entry: String
  for +fs: List<&2, K.Source>
  {K.of(entry, fs) == K.of.fuel(K.walk.fuel(fs), entry, fs) : K.Walked}
