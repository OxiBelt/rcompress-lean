import RCompress.Formats.Zstd.Huffman.Reduction.ReservedCounts

open RCompress Zstd.FSE Zstd.Huffman.Reduction

def main : IO Unit := do
  IO.println "mass,negative,exact_bits,reservations,extra_holes,with_holes"
  for n in [1:65] do
    let all := List.replicate n (-1 : Int)
    let cost := (putCounts n all).length
    unless cost == debt n && (reserves all 2).length == n do throw <| IO.userError "negative"
    for h in [0,1,2,3,4] do
      let ps := List.replicate h 0 ++ all
      let padded := (putCounts n ps).length
      unless cost ≤ padded && count ps == n do throw <| IO.userError "holes"
      IO.println s!"{n},{count ps},{cost},{(reserves ps 2).length},{h},{padded}"
