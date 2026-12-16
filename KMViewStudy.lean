import RCompress.Formats.Zstd.Huffman.Pairs.FlatWindow
import RCompress.Formats.Zstd.Huffman.Alternating.PriceScan

open RCompress Zstd Zstd.FSE Zstd.Huffman Zstd.Huffman.Alternating
def main : IO Unit := do
  IO.println "log,mass0,origin,count,states,updates,price"
  for d in [5,6] do
    for m in [1,4,15,21,24,25,26,27,29,30,31] do
      let t := build d [Int.ofNat m,Int.ofNat (2^d-m)]
      let idx := prepare t 2
      for a in ([0,3,5,16,31,48,97,113,114,127,128,240] : List Pairs.Origin) do
        let ws := Pairs.weights a
        let some c := forecast idx ws | throw <| IO.userError "forecast"
        let some (i,j,bits) := encodeDual t ws | throw <| IO.userError "dual"
        let some raw := writeDuo t ws | throw <| IO.userError "wire"
        unless c.left == i && c.right == j && c.bill == bits.length &&
            payloadPrice t 2 ws == some raw.length do throw <| IO.userError "comparison"
        IO.println s!"{d},{m},{a.val},{ws.length},{(idx 0).states.size+(idx 1).states.size},{c.bill},{raw.length}"
