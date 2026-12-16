import RCompress.Formats.Zstd.Huffman.Pairs.StreamDispatch

open RCompress Zstd Zstd.Huffman Zstd.Huffman.Pairs

def other : Book := ⟨List.replicate 16 4,5,by decide⟩

def main : IO Unit := do
  IO.println "start,identified,one_valid,four_valid,short_reject,missing_jump"
  for a in List.finRange 241 do
    let b := Pairs.book a
    let xs := (List.range 21).map (fun i => restore a (i%16))
    let one := forward a xs
    let fourBytes := parallelWire a xs
    let h : Literals.Header := ⟨3,21,one.length,false⟩
    let g : Literals.Header := ⟨3,21,fourBytes.length,true⟩
    unless identify b == some a && Pairs.compile b h one == some xs &&
        Pairs.compile b g fourBytes == some xs && validator b h one.toArray &&
        validator b g fourBytes.toArray && !validator b h one.dropLast.toArray &&
        !validator b g (fourBytes.drop 1).toArray do throw <| IO.userError "dispatch"
    IO.println s!"{a.val},true,true,true,true,true"
  unless (identify other).isNone do throw <| IO.userError "synthetic book"
