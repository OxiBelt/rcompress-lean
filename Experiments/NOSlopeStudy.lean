import RCompress.Algorithms.Reservation.InverseSlope

namespace Experiments.NOSlopeStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Inverse

def run : IO Unit := do
  IO.println "unit,held,peak,factor,targets,skippedCapacity,beyondLiveShape,maxExtra"
  for d in [1,2,3,5,7,16,256] do
    for (h,p) in [(d,2*d),(d+1,2*d+1),(2*d,4*d),(3*d,3*d),(4*d,3*d+1),(5*d,5*d+1)] do
      let a := Inverse.factor h p d
      let mut strict := 0
      let mut beyond := 0
      let mut extra := 0
      let mut prev := 0
      for y in [1:4097] do
        let j := parent h p d y
        unless prev ≤ j && j < y && j*a < y*d && y*d ≤ a*(j+1)+d do
          throw <| IO.userError "contraction"
        let delta := y*d-a*(j+1)
        if 0 < delta then beyond := beyond+1
        if j+1 < y then strict := strict+1
        extra := max extra delta
        prev := j
      IO.println s!"{d},{h},{p},{a},4096,{strict},{beyond},{extra}"

end Experiments.NOSlopeStudy
