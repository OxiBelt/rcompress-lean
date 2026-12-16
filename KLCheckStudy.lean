import RCompress.Formats.Zstd.Huffman.Pairs.FourCheck

open RCompress Zstd.Huffman Zstd.Huffman.Pairs

def main : IO Unit := do
  IO.println "regenerated,bytes,mutants,accepted,rejected"
  for n in List.range' 6 30 ++ [127,128,129,257] do
    let raw := parallelWire 161 (List.replicate n 169)
    let changes := (List.range raw.length).flatMap (fun i =>
      [raw.set i 0,raw.set i 1,raw.set i 16,raw.set i 255])
    let mut accepted := 0
    for bs in changes do
      let v := probeFour n bs.toArray
      unless v == (readFour (Pairs.book 161).alphabet n bs).isSome do
        throw <| IO.userError "sparse validator"
      if v then accepted := accepted+1
    unless probeFour n raw.toArray && !probeFour n raw.dropLast.toArray &&
        !probeFour n (raw++[1]).toArray do throw <| IO.userError "length"
    IO.println s!"{n},{raw.length},{changes.length},{accepted},{changes.length-accepted}"
