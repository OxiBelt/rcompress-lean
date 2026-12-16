import RCompress.Formats.Brotli.Scalars.AbsoluteTarget

open RCompress Brotli Brotli.Scalars

def main : IO Unit := do
  IO.println "length,all,probes,accepted,signedGap,wrongKey,inert"
  for n in [0,1,2,3,4,7,12,17,24,31] do
    for mode in [false,true] do
      let mut accepted := 0
      let mut invalid := 0
      let mut mismatch := 0
      let mut vacuous := 0
      for i in [:256] do
        let xs := (List.range n).map fun j => UInt8.ofNat (i+j*(19+i%11))
        let shifted := applyShift mode (if i%2 == 0 then 32768 else 2097151) xs
        for ys in [xs,shifted,xs.reverse,xs.dropLast,shifted.set 0 255,shifted++[33]] do
          let result := replay mode xs ys
          let src := prepare mode xs
          let dst := prepare mode ys
          unless src.find dst == result do throw <| IO.userError "query"
          if result.isSome then accepted := accepted+1
          else if src.key == dst.key then invalid := invalid+1
          else mismatch := mismatch+1
          if src.width == 1 then vacuous := vacuous+1
      IO.println s!"{n},{mode},1536,{accepted},{invalid},{mismatch},{vacuous}"
