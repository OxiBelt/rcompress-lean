import RCompress.Formats.Zstd.Templates.OfferMinimum

open RCompress Zstd Huffman Templates Reduction
def main : IO Unit := do
  IO.println "origin,count,streams,balanced,chosen,narrower"
  for a in ([0,1,17,48,97,113,114,140,200,240] : List Pairs.Origin) do
    let ws := Pairs.weights a
    let some h := Alternating.render Alternating.Balanced.table ws
      | throw <| IO.userError "weights"
    for n in [6,8,9,16,48,129,256,1023,1024] do
      let xs := (List.range n).map (fun i => Pairs.restore a (i%16))
      let q := quick plain none xs
      for four in [false,true] do
        if !four && n ≥ 1024 then continue
        let b := Literals.fresh (Pairs.book a) h four xs
        unless q.size ≤ b.length do throw <| IO.userError "price"
        IO.println s!"{a.val},{n},{if four then 4 else 1},{b.length},{q.size},{decide (q.size < b.length)}"
