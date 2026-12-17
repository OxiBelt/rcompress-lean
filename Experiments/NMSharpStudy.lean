import RCompress.Algorithms.Reservation.TrafficThreshold
import RCompress.Algorithms.Reservation.JointEnvelope

namespace Experiments.NMSharpStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Joint

def run : IO Unit := do
  IO.println "base,feasible,exactCurve,refinedDominance,dominatedAtBase"
  for d in [1,2,3,4,6,8,12,16,24,32] do
    let mut exactCurve := 0
    let mut dominated := 0
    let mut refined := 0
    for h in [d+1:2*d+3] do
      for p in [2*d+1:3*d+3] do
        let some r := Joint.threshold h p d | throw <| IO.userError "range"
        let a := speed h p d
        let m := a-d
        let point := (a*m,(a+d)*m,a*a)
        let current := (h*m,p*m,r*m)
        let onCurve := decide (d < h ∧ h ≤ 2*d ∧ p = h+d ∧ h*h = r*(h-d))
        unless (current == point) == onCurve && point.1 ≤ current.1 &&
            point.2.1 ≤ current.2.1 && point.2.2 ≤ current.2.2 do
          throw <| IO.userError "dominance witness"
        if onCurve then exactCurve := exactCurve+1
        else if a == h && p == h+d then refined := refined+1
        else dominated := dominated+1
    IO.println s!"{d},{exactCurve+refined+dominated},{exactCurve},{refined},{dominated}"

end Experiments.NMSharpStudy
