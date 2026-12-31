# proofs of laws/ParseReadsTheSections.bend
import Base
import ../src/ledger/manifest.bend as M
import ../src/ledger/sections.bend as S
import emerging-eztoml@0.11.0.0/main.bend as E
import ../laws/ParseReadsTheSections.bend as Laws

def Laws.parse_reads_the_sections(_text, _bad, _name, _pairs, sects, e):
  %e : {M.told(M.parse.go(_, S.strays(E.root(E.parse(_text)))))
      == M.told(M.read(S.first(_bad, S.strays(E.root(E.parse(_text)))), sects)) : M.Read}
  {==}
