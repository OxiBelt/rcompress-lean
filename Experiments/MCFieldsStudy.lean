import RCompress.Formats.Brotli.Segmentation.StripePairs

namespace Experiments.MCFieldsStudy

open RCompress Brotli Brotli.Segment

open Brotli.Segment.Joint

def run : IO Unit := do
  IO.println "fieldBits,pairs,masks,results,highBitsSet,largest"
  for s in [1,2,4,8,16,32,64,128,256] do
    for n in [1,2,3,8,31] do
      let mut peak := 0
      for trial in [:24] do
        let m := if trial == 0 then (Nat.shiftLeft 1 (2*s*(n+1)))-1 else
          Graph.gather (List.range (2*s*(n+1))) fun i =>
            if (i*trial+i*i)%29 < trial then 2^i else 0
        let result := Joint.combine s n m
        unless result >>> (2*s*n) == 0 do throw <| IO.userError "extent"
        for i in [:n] do
          let a := Joint.field s (2*i) m
          let b := Joint.field s (2*i+1) m
          let y := Joint.field (s+s) i result
          unless y == a+b do throw <| IO.userError "field"
          peak := max peak y
      IO.println s!"{s},{n},24,{24*n},0,{peak}"

end Experiments.MCFieldsStudy
