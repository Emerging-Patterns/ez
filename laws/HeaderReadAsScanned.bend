# The imports `ez lock` reads from a source are the ones a scan of the whole
# file finds, in the same order.
#
# This is internal behavior, not interface. ez has two readers of import
# lines. The package walk `ez add` and `ez publish` run scans a file to its
# end (`K.scan`), since a foreign import may stand in any body. The lock wants
# only the modules, which all stand in the header, so it stops at the line
# that ends it (`K.header`). If the two disagreed about one file, a package
# could be added and then missing from the lock, or locked and not found by
# the walk.
import Base
import ../src/pkg/pkg.bend as K

# LAW: for any text at all, reading its header finds the modules a scan of
# all of it finds
law header_as_scanned:
  for +text: String
  {K.header(text) == K.scan.mods(K.scan(text)) : List<&2, String>}
