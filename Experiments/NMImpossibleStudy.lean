import RCompress.Algorithms.Reservation.TightMemory

namespace Experiments.NMImpossibleStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Joint

def run : IO Unit := do
  IO.println "denominator,held,peak,traffic,deficit,exponent,obstructionBits"
  for d in [1,2,3,4,5,6,7,8,12,16] do
    for a in [d:2*d] do
      for r in ([4*d,if d == a then 8*d else (a*a-1)/(a-d)] : List Nat).eraseDups do
        let target := fence r d
        let exp := 6*d*r
        unless !decide (Joint.Feasible a (a+d) r d) &&
            target == 48*r*d*2^(2*exp) && target > 0 do throw <| IO.userError "obstruction"
        IO.println s!"{d},{a},{a+d},{r},{a*a+r*d-r*a},{exp},{target.log2+1}"

end Experiments.NMImpossibleStudy
