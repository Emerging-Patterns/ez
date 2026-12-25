# A git source with no tag is written with the keys it does have and nothing
# where the tag would be, and one at the top of its checkout with nothing
# where its root would be, which is what a section with no `root` means.
import Base
import ../src/ledger/manifest.bend as M
import ../src/ledger/render.bend as Rend

# LAW: so a git source with no tag, below the top of its checkout, writes the
# four keys it does have and nothing where the tag would be.
law source_omits_absent_tag:
  for url: String
  for rev: String
  for +root: String
  for nar: String
  for below: {String.eq(root, ".") == False{} : Bool}
  {Rend.source(M.Git{url, rev, "", root, nar, False{}})
    == Rend.line("git", url) ++ Rend.line("rev", rev) ++ Rend.line("root", root)
      ++ Rend.line("narHash", nar) ++ Rend.line.bare("vendor", "") : String}

# LAW: and one at the top writes no root, whatever else it has
law source_omits_top_root:
  for url: String
  for rev: String
  for tag: String
  for nar: String
  for vend: Bool
  {Rend.source(M.Git{url, rev, tag, ".", nar, vend})
    == Rend.line("git", url) ++ Rend.line("rev", rev) ++ Rend.line("tag", tag)
      ++ Rend.line("narHash", nar) ++ Rend.line.bare("vendor", Rend.vendor.word(vend)) : String}
