import RCompress.Formats.Zstd.Templates.Schedule.FeasibleBlocks

open RCompress Zstd Huffman Templates Templates.Schedule
def main : IO Unit := do
  IO.println "low,span,bytes,plain,reuse,available,selected"
  for low in [0,1,48,93,120,200,240] do
    for d in [0,1,7,14,15,16] do
      for n in [0,1,6,11,38,39,256] do
        let xs := (List.range n).map (fun i => UInt8.ofNat (low+i%(d+1)))
        let j := job xs
        unless (active j).length ≤ 16 && j.plain == (selectBlock true xs).bytes.length do
          throw <| IO.userError "admission"
        for a in (active j).take 1 do
          let fresh := (Plan.mk a true).block false xs
          let same := (Plan.mk a false).block true xs
          unless same.bytes.length == j.reuse && fresh.bytes.length == j.reuse+charge none a do
            throw <| IO.userError "charge"
        IO.println s!"{low},{d},{n},{j.plain},{j.reuse},{j.allowed.length},{(active j).length}"
