# proofs of laws/SourceOmitsAbsentTag.bend
import Base
import ../src/ledger/render.bend as Rend
import ../laws/SourceOmitsAbsentTag.bend as Laws

# The tag's line is the empty string, and nothing appended in front of a run
# of appends changes the run.
def Laws.source_omits_absent_tag(url, rev, root, nar, below):
  %Equal.sym(Bool, String.eq(root, "."), False{}, below)
    : {Rend.line("git", url) ++ Rend.line("rev", rev) ++ Rend.line("tag", "")
        ++ Rend.line("root", Bool.pick(String, _, "", root)) ++ Rend.line("narHash", nar) ++ Rend.line.bare("vendor", "")
      == Rend.line("git", url) ++ Rend.line("rev", rev) ++ Rend.line("root", root) ++ Rend.line("narHash", nar)
        ++ Rend.line.bare("vendor", "") : String}
  {==}

def Laws.source_omits_top_root(_url, _rev, _tag, _nar, _vend):
  {==}
