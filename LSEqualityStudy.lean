import RCompress.Formats.Brotli.Scalars.ImageEquality

open RCompress Brotli Brotli.Scalars

def main : IO Unit := do
  IO.println "bytes,all,words,queries,accepted,keyHits,wrongPhase"
  for n in [1,2,3,4,8,17,24,31] do
    for every in [false,true] do
      let mut hit := 0
      let mut total := 0
      let mut keys := 0
      for i in [:64] do
        let xs := (List.range n).map (fun j => UInt8.ofNat (i*13+17*j+j*j*37))
        for p in ([0,1,127,2047,32767,32768,65535] : List Parameter) do
          let out := applyUnits (.shift p.val) every xs
          for ys in [xs,out,out.dropLast,out.reverse,out++[0],out.set 0 241] do
            let eq := normal every xs == normal every ys
            let actual := eq && displacement p%period every xs == difference every xs ys
            unless actual == (out == ys) do throw <| IO.userError "signature"
            if eq then keys := keys+1
            if actual then hit := hit+1
            total := total+1
      IO.println s!"{n},{every},64,{total},{hit},{keys},{keys-hit}"
