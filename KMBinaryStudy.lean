import RCompress.Formats.Zstd.Huffman.Alternating.BinaryTables

open RCompress Zstd.Huffman Zstd.Huffman.Alternating
def main : IO Unit := do
  IO.println "start,updates,balanced,oracle2"
  let candidates := menu 2
  for a in List.finRange 241 do
    let ws := Pairs.weights a
    let some (_,n) := select candidates ws | throw <| IO.userError "menu"
    let some v := render Balanced.table ws | throw <| IO.userError "balanced"
    unless v.length == (a.val+23)/8+4 && n ≤ v.length && v.length ≤ 36 do
      throw <| IO.userError "fallback"
    IO.println s!"{a.val},{a.val+13},{v.length},{n}"
