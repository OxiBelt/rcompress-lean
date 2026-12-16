import RCompress.Formats.Zstd.Templates.EmptySections

open RCompress Zstd Templates Huffman
def main : IO Unit := do
  IO.println "start,source,transmitted_tree,payload,sequence_count"
  for a in ([0,48,140,240] : List Pairs.Origin) do
    for n in [0,1,6,15,38,128,1023,1024,16384,131072] do
      let xs := (List.range n).map (fun i => Pairs.restore a (i%16))
      for fresh in [false,true] do
        let p : Plan := ⟨a,fresh⟩
        let b := p.block true xs
        unless b.size == p.cost n + 1 && b.size ≤ 65566 && b.payload.getLast? == some 0 do
          throw <| IO.userError "block"
        IO.println s!"{a.val},{n},{fresh},{b.size},0"
