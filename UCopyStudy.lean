import RCompress.Formats.Zstd.Reverse.MergeCopies

open RCompress LZ Zstd Backward.Fuse

def main : IO Unit := do
  IO.println "distance,periods,match,output,before_tokens,after_tokens,deflate_valid"
  for d in [1,2,3,5,8,16,31,64] do
    let bytes := (List.range d).map UInt8.ofNat
    for k in [2,3,5,8] do
      for n in [3,4,30,33,34,64,130,258] do
        let ts := bytes.map Token.lit ++ List.replicate k (Token.copy d n)
        let v := (List.range (d+k*n)).map fun i => UInt8.ofNat (i%d)
        let shorter := fold ts
        let other := LZ.decode Deflate.limits [] shorter
        unless LZ.decode Group.limits [] ts == some v &&
            LZ.decode Group.limits [] shorter == some v &&
            LZ.decode Deflate.limits [] ts == some v &&
            other.isSome == decide (k*n ≤ 258) do throw <| IO.userError "coalescing"
        IO.println s!"{d},{k},{n},{v.length},{ts.length},{shorter.length},{other.isSome}"
