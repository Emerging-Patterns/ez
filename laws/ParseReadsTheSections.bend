import Base
import ../src/toml/toml.bend as T
import ../src/ledger/manifest.bend as M
import ../src/ledger/sections.bend as S
import emerging-eztoml@0.11.0.0/main.bend as E

# LAW: the ledger is read out of the sections the parse found, the first
# syntax error it found and, without one, the entry it would lose
# (laws/LedgerKeepsEveryEntry.bend), and out of nothing else
law parse_reads_the_sections:
  for +text: String
  for bad: String
  for name: String
  for pairs: List<&2, T.Kv>
  for sects: List<&2, T.Sect>
  for e: {T.Toml{bad, name, pairs, sects} == T.parse(text) : T.Toml}
  {M.parse(text) == M.told(M.read(S.first(bad, S.strays(E.root(E.parse(text)))), sects)) : M.Read}
