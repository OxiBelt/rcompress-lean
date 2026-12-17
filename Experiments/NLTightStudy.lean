import RCompress.Algorithms.Reservation.UniformThreshold

namespace Experiments.NLTightStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation

def run : IO Unit := do
  IO.println "denominator,depth,lastDemand,reach,events,writes,acceptsAtFour,acceptsOneUnitBelow"
  for d in [1,2,3,4,7,8,16,32,128,256] do
    if pos : 0 < d then
      for i in [0,1,2,3,4,5,8,12,16,20,30,40,61] do
        let v := 2^(i+1)
        let b := doubling v
        let n := 2^i+1
        let cost := (atDemand n b).writes
        let passes := accepts (ratio (2*d) (3*d) (4*d) d pos) b
        let cheaper := accepts (ratio (2*d) (3*d) (4*d-1) d pos) b
        unless passes && cost+1 == 4*2^i && cheaper == decide (n ≤ 5*d) do
          throw <| IO.userError "near-threshold schedule"
        IO.println s!"{d},{i},{n},{v},{b.length},{cost},{passes},{cheaper}"

end Experiments.NLTightStudy
