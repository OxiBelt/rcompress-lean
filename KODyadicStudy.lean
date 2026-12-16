import RCompress.Formats.Zstd.Huffman.Reduction.DyadicFloor

open RCompress Zstd Zstd.Huffman Zstd.Huffman.Alternating
def main : IO Unit := do
  IO.println "method,log,slots,present,smallest_gap,largest_gap"
  let tables : List FSE.Description := [
    ⟨5,[16,16]⟩,⟨6,[32,32]⟩,⟨5,[16,8,8]⟩,⟨5,[8,16,4,4]⟩,
    ⟨6,[16,32,0,8,4,2,-1,1]⟩,⟨5,[1,-1,2,4,8,16]⟩]
  for (d,i) in tables.zipIdx do
    let mut present := 0
    let mut lowGap := 1000
    let mut highGap := 0
    let fees := Reduction.row (.normalized d)
    for (v,j) in fees.zipIdx do
      if let some f := v then
        let min := (j+23)/8+4
        unless f ≥ min do throw <| IO.userError "power"
        present := present+1
        lowGap := Nat.min lowGap (f-min)
        highGap := Nat.max highGap (f-min)
    unless present > 0 do throw <| IO.userError "empty"
    IO.println s!"{i},{d.log},{d.weights.length},{present},{lowGap},{highGap}"
