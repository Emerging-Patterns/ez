# a relative path read from the root, written as the way back to it from a
# directory under the root, and read from that directory, is the path the root
# read. So an entry ez writes out into a member's ledger names the repository
# the root's ledger names. The directory is one of plain names, as a member's
# is. A URL, an absolute path and a `git@` one are kept as they are, so the
# premises are that neither the path, nor its normal form, nor the way back is
# one of those.
import Base
import ../src/pkg/path.bend as P
import ./defs/PlainNames.bend as D

# LAW: there and back is where the root read it
law there_and_back:
  for +dir: String
  for +url: String
  for +names: {D.plain(dir) == True{} : Bool}
  for +rel: {P.fixed(url) == False{} : Bool}
  for +kept: {P.fixed(P.anchor("", url)) == False{} : Bool}
  for +way: {P.fixed(P.back(dir, P.anchor("", url))) == False{} : Bool}
  {P.anchor(dir, P.back(dir, P.anchor("", url))) == P.anchor("", url) : String}
