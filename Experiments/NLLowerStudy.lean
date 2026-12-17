import RCompress.Algorithms.Reservation.FiniteObstruction

namespace Experiments.NLLowerStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation

def run : IO Unit := do
  IO.println "numerator,denominator,exponent,obstructionBits,obstruction"
  for d in [1,2,3,4,5,8,16,32] do
    for r in ([0,d,2*d,3*d,4*d-2,4*d-1] : List Nat).eraseDups do
      let v := obstruction r d
      unless 0 < v && v == 32*d*2^(16*r) && r < 4*d do
        throw <| IO.userError "finite limit"
      IO.println s!"{r},{d},{8*r},{v.log2+1},{v}"

end Experiments.NLLowerStudy
