import RCompress.Formats.Zstd.Huffman.Pairs.FlatWindow
import RCompress.Formats.Zstd.Huffman.Reduction.QuoteInvariance

open RCompress Zstd FSE Huffman Huffman.Reduction
def main : IO Unit := do
  IO.println "log,origin,tail_mass,reserved,positions,payload_bytes,all_read"
  for d in [5,6] do
    for a in ([0,1,11,48,97,128,240] : List Pairs.Origin) do
      let ws := Pairs.weights a
      for m in [3,5,8,10] do
        for r in [:m+1] do
          let x := Int.ofNat (2^d-m-5)
          let t := build d (x::5::arrange m r 0)
          let some bits := writeDuo t ws | throw <| IO.userError "payload"
          for k in [:r+1] do
            let u := build d (x::5::arrange m r k)
            unless readDuo u bits == some ws do throw <| IO.userError "replay"
          IO.println s!"{d},{a.val},{m},{r},{r+1},{bits.length},true"
