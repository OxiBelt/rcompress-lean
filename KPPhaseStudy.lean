import RCompress.Formats.Zstd.Templates.PhaseChanges

open RCompress Zstd Huffman Templates
def main : IO Unit := do
  IO.println "n,origin,raw_section,fresh,reuse,raw_block,fresh_block,reuse_block"
  for n in List.range 50 ++ [1023,1024,4095,4096,16383,16384,131072] do
    for a in ([0,3,48,97,121,187,240] : List Pairs.Origin) do
      let f := (Plan.mk a true).cost n
      let r := (Plan.mk a false).cost n
      let raw := n+(Literals.rawHeader 0 n).length
      unless (n > 16 || raw ≤ f) && (n < 33 || f < raw) && (n < 7 || r < raw) &&
          (n < 39 || f+1 < n) && (n < 11 || r+1 < n) do throw <| IO.userError "cost"
      IO.println s!"{n},{a.val},{raw},{f},{r},{n+3},{f+4},{r+4}"
