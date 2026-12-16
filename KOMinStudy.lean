import RCompress.Formats.Zstd.Huffman.Reduction.BinaryMinimum

open RCompress Zstd Huffman Alternating Reduction

def main : IO Unit := do
  IO.println "origin,two_slot,full,header"
  for a in ([0,48,97,113,114,240] : List Pairs.Origin) do
    let ws := Pairs.weights a
    let some h := search ws | throw <| IO.userError "missing"
    let base := small a
    let some (b,r) := readBook (h++[37,19]) | throw <| IO.userError "book"
    unless b.widths == Pairs.widths a && b.depth == 4 && h.length ≤ base.length &&
        r == [37,19] do throw <| IO.userError "result"
    IO.println s!"{a.val},{base.length},{h.length},{String.intercalate "-" (h.map (fun x => toString x.toNat))}"
