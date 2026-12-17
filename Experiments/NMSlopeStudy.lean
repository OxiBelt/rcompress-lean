import RCompress.Algorithms.Reservation.TradeSlope

namespace Experiments.NMSlopeStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Joint

def run : IO Unit := do
  IO.println "denominator,orderedPairs,positiveDifferences,minimumCrossGap"
  for d in [2,3,4,5,7,8,16,31,32,64,128,256] do
    let mut comparisons := 0
    let mut positive := 0
    let mut low := 100*d^3
    for b in [d+1:2*d] do
      for a in [b+1:2*d+1] do
        let lhs := a*a*(b-d)
        let rhs := b*b*(a-d)
        unless rhs-lhs == (a-b)*(d*d-(a-d)*(b-d)) do throw <| IO.userError "gap"
        comparisons := comparisons+1
        if lhs < rhs then positive := positive+1
        low := min low (rhs-lhs)
    unless comparisons == positive do throw <| IO.userError "slope"
    IO.println s!"{d},{comparisons},{positive},{low}"

end Experiments.NMSlopeStudy
