import RCompress.Formats.Zstd.Huffman.Pairs.FlatWindow

open RCompress Zstd.Huffman Zstd.Huffman.Pairs
def main : IO Unit := do
  IO.println "start,weights,depth,leaves,direct,direct_bytes"
  for a in List.finRange 241 do
    let ws := weights a
    let some (widths',depth) := finish ws | throw <| IO.userError "weights"
    unless widths' == widths a && depth == 4 && widths'.count 4 == 16 do
      throw <| IO.userError "tree"
    if ws.length ≤ 128 then
      let v := directWeights ws
      let some (b,r) := readBook (v++[99]) | throw <| IO.userError "direct"
      unless b.widths == widths' && r == [99] && a.val ≤ 113 do throw <| IO.userError "header"
      IO.println s!"{a.val},{ws.length},{depth},16,true,{v.length}"
    else
      unless a.val > 113 do throw <| IO.userError "threshold"
      IO.println s!"{a.val},{ws.length},{depth},16,false,-"
