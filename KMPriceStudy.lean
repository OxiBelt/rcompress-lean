import RCompress.Formats.Zstd.Huffman.Alternating.PriceCursor

open RCompress Wire Zstd.FSE Zstd.Huffman.Alternating

def main : IO Unit := do
  IO.println "log,first_mass,symbol,successors,states,zero_fee,wide_fee"
  for d in [5,6] do
    let cap := 2^d
    for m in [1:cap] do
      let t := build d [Int.ofNat m,Int.ofNat (cap-m)]
      for x in [0,1] do
        let idx := t.compileOne x
        let mut zeroFee := 0
        let mut wideFee := 0
        for y in [:cap] do
          let some (i,c) := fee idx y | throw <| IO.userError "lookup"
          let some (j,bs) := t.linear x y | throw <| IO.userError "baseline"
          unless i == j && c == bs.length do throw <| IO.userError "fee"
          if c == 0 then zeroFee := zeroFee+1
          if c == idx.partition.log+1 then wideFee := wideFee+1
        IO.println s!"{d},{m},{x},{cap},{idx.states.size},{zeroFee},{wideFee}"
