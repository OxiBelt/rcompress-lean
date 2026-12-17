import RCompress.Algorithms.Reservation.LayerCount

namespace Experiments.NMLogStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Joint

def run : IO Unit := do
  IO.println "denominator,multiplier,start,stepLimit,firstDouble,afterBound"
  for d in [1,2,3,4,7,8,16,31,64,255] do
    for a in ([d+1,d+d/4+1,d+d/2+1,2*d] : List Nat).eraseDups do
      let bound := interval a d
      for x in [1,2,3,7,16,256,4096,32768,8388608] do
        let mut y := x
        let mut first := 0
        for _ in [0:bound] do
          if 2*x ≤ y then break
          first := first+1
          y := target a d y
        let high := Joint.iterate a d bound x
        unless y ≥ 2*x && y ≤ high && bound ≤ d do throw <| IO.userError "doubling interval"
        IO.println s!"{d},{a},{x},{bound},{first},{high}"

end Experiments.NMLogStudy
