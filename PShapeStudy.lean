import RCompress.Algorithms.Waves.TransferShape

open RCompress LZ LZ.Wave Direct Shape

namespace PShapeStudy

def test (w cap : Nat) : IO Unit := do
  let mut records := 0
  let mut changes := 0
  let mut comparisons := 0
  let mut linear := 0
  for n in [1,2,3,4,5,w,w+1,2*w-1,3*w+1,258,2^40+1] do
    for d in [1:cap+1] do
      records := records+1
      let limit := cut w cap n d
      let high := price w cap n d
      if limit > 0 then changes := changes+1
      for i in [1:w+1] do
        let x := act w cap n d i
        unless x.issued == (if i ≤ limit then high-1 else high) do throw <| IO.userError "levels"
        for j in [i:w+1] do
          let y := act w cap n d j
          unless x.issued ≤ y.issued do throw <| IO.userError "monotonicity"
          if x.issued == y.issued then
            unless x.used+min j (min w d) == y.used+min i (min w d) do
              throw <| IO.userError "slope"
            linear := linear+1
          comparisons := comparisons+1
  IO.println s!"{w},{cap},{records},{changes},{comparisons},{linear}"

end PShapeStudy

def main : IO Unit := do
  IO.println "width,cap,transfers,nonzero_threshold,pairs,same_level"
  for w in [1,2,3,4,5,8,12,16,24,32,48] do
    for cap in [w,2*w-2,2*w] do PShapeStudy.test w cap
