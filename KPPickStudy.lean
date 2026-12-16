import RCompress.Formats.Zstd.Templates.BookPolicy

open RCompress Zstd Huffman Templates
def main : IO Unit := do
  IO.println "prior,low,spread,eligible,origin,reuse"
  for a in ([0,1,48,113,120,191,240] : List Pairs.Origin) do
    for start in [0,48,97,112,113,114,120,140,191,239,240] do
      for size in [0,1,6,13,14,15,16] do
        let top := min 255 (start+size)
        let xs := [UInt8.ofNat start,UInt8.ofNat top]
        let chosen := route (some (Pairs.book a)) xs
        let available := decide (top-start < 16)
        let reuse := decide (a.val ≤ start ∧ top < a.val+16)
        unless chosen.isSome == available do throw <| IO.userError "shape"
        if let some p := chosen then
          unless (!p.fresh) == reuse && xs.all (fun x => decide (Pairs.Inside p.origin x)) do
            throw <| IO.userError "mode"
          IO.println s!"{a.val},{start},{top-start},true,{p.origin.val},{reuse}"
        else IO.println s!"{a.val},{start},{top-start},false,-,false"
