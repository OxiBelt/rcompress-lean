import RCompress.Formats.Zstd.Huffman.Pairs.TenProbes

open RCompress Zstd.Huffman.Pairs

def main : IO Unit := do
  IO.println "symbols,bytes,offset,legal_values,rejected_values"
  for n in [6,7,8,9,10,11,127,256,1023,131072] do
    for i in required n do
      let valid := (List.range 256).countP (fun x => acceptsAt n i (UInt8.ofNat x))
      unless i < fourSize n && (valid == 1 || valid == 16) do throw <| IO.userError "field"
      IO.println s!"{n},{fourSize n},{i},{valid},{256-valid}"
