import RCompress.Formats.Zstd.Templates.DeferredOffer

open RCompress Zstd Huffman Templates
def main : IO Unit := do
  IO.println "start,weight_bytes,quoted,one_ceil,four_floor"
  for a in List.finRange 241 do
    let f : Plan := ⟨a,true⟩
    let r : Plan := ⟨a,false⟩
    let field := f.overhead
    for n in [0,1,6,31,32,1023,1024,16383,16384,131072] do
      unless f.price n == f.bill n && r.price n == r.bill n &&
          f.price n == field+r.price n do throw <| IO.userError "defer"
    IO.println s!"{a.val},{field},{f.price 0-r.price 0},{f.price 1023},{f.price 1024}"
