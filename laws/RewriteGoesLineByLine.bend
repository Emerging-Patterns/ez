import Base
import ../src/ledger/upgrade.bend as U
import ./defs/WorldAfterLock.bend as D1

# LAW: a source is rewritten line by line: its lines afterwards are its lines
# before, each put through every move, and no more
law rewrite_by_line:
  for +ss: List<&2, U.Swap>
  for +text: String
  for +ok: {D1.moves.ok(ss) == True{} : Bool}
  {String.lines(U.reimport.many(ss, text))
    == U.reimport.many.lines(ss, String.lines(text)) : List<&2, String>}

# LAW: and the text is those lines joined back, though the rewrite makes each
# move's two starts once, and tries the moves only on a line that begins an
# import
law rewrite_joined:
  for +ss: List<&2, U.Swap>
  for +text: String
  {U.reimport.many(ss, text) == String.join(U.reimport.many.lines(ss, String.lines(text)), "\n") : String}
