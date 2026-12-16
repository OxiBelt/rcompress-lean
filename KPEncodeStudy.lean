import RCompress.Formats.Zstd.Templates.PairedSection

open RCompress Zstd Huffman Templates

def main : IO Unit := do
  IO.println "origin,literals,fresh,reuse,weight_header"
  for a in ([0,1,2,9,11,48,97,113,114,120,188,240] : List Pairs.Origin) do
    for n in [0,1,6,7,11,15,16,31,32,255,1023,1024,1025] do
      let xs := (List.range n).map (fun i => Pairs.restore a ((i*3+i/3)%16))
      let f : Plan := ⟨a,true⟩
      let r : Plan := ⟨a,false⟩
      let u := f.write xs
      let v := r.write xs
      let some (y,some b,[]) := Pairs.parse none n u | throw <| IO.userError "fresh"
      let some (z,some c,[]) := Pairs.parse (some b) n v | throw <| IO.userError "reuse"
      unless xs == y && xs == z && b.widths == c.widths && u.length == f.bill n &&
          v.length == r.bill n && u.length == v.length+f.overhead do
        throw <| IO.userError "section"
      IO.println s!"{a.val},{n},{u.length},{v.length},{f.overhead}"
