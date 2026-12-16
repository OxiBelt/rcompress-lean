import RCompress.Formats.Brotli.Scalars.ScalarCensus

open RCompress Brotli Brotli.Scalars

def main : IO Unit := do
  IO.println "length,mode,inputs,miss,one,count32,count512,countAll"
  for n in [0,1,2,3,4,8,17,31] do
    for every in [false,true] do
      let mut count := Array.replicate 5 0
      for i in [:128] do
        let xs := (List.range n).map (fun j => UInt8.ofNat (i*19+73*j+23*j*j))
        for d in [0,1,63,127,2047,32767,32768,65535,65536,2064383,2064384,2097151] do
          let ys := applyShift every d xs
          let c := aliases every xs ys
          let j := [0,1,32,512,65536].idxOf c
          unless j < 5 do throw <| IO.userError "census"
          match least every xs ys with
          | none => unless c == 0 do throw <| IO.userError "empty"
          | some p =>
            unless c > 0 && p < 65536 && applyUnits (.shift p) every xs == ys do
              throw <| IO.userError "witness"
          count := count.modify j (·+1)
      IO.println s!"{n},{every},1536,{count[0]!},{count[1]!},{count[2]!},{count[3]!},{count[4]!}"
