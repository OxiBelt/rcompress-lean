import RCompress.Formats.Brotli.Snapshots.Pages.ReadConsecutive

namespace Experiments.MLCombStudy

open RCompress RCompress.Brotli RCompress.Wire RCompress.Brotli.Snapshots
open RCompress.Brotli.Snapshots.Page

def run : IO Unit := do
  IO.println "left,right,offsets,values,separateBytes,combinedBytes"
  for a in [0,1,2,3,4,7,8,12,15,31] do
    for b in [0,1,2,3,4,7,8,12,15,31] do
      let mut before := 0
      let mut after := 0
      let mut cases := 0
      for i in [:8] do
        for j in [:112] do
          let x := (j*257+17)%2^a
          let y := (j*127+43)%2^b
          let raw := (Wire.pack (Wire.low i j ++ Wire.low a x ++ Wire.low b y ++ Wire.low 9 347)).toArray
          let z := IndexBits.fetch raw i (a+b)
          unless z == x+2^a*y && IndexBits.fetch raw i a == x &&
              IndexBits.fetch raw (i+a) b == y do throw <| IO.userError "fields"
          before := before+IndexBits.needed i a+IndexBits.needed (i+a) b
          after := after+IndexBits.needed i (a+b)
          cases := cases+1
      IO.println s!"{a},{b},8,{cases},{before},{after}"

end Experiments.MLCombStudy
