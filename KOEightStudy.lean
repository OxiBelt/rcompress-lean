import RCompress.Formats.Zstd.Huffman.Reduction.EightTables

open RCompress Zstd Huffman Alternating Reduction
def main : IO Unit := do
  IO.println "origin,table,first_mass,limit,actual,decoded"
  for a in List.finRange 241 do
    let h := fastHeader a
    let some (b,tail) := readBook (h++[1,2,3,4]) | throw <| IO.userError "header"
    unless b.widths == Pairs.widths a && b.depth == 4 && tail == [1,2,3,4] &&
        h.length ≤ bound a && bound a ≤ 14 do throw <| IO.userError "coverage"
    IO.println s!"{a.val},{(group a).val},{coefficient (group a)},{bound a},{h.length},true"
