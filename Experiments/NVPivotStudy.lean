import RCompress.Algorithms.Reservation.ShiftedPivot

namespace Experiments.NVPivotStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Regret
open RCompress.LZ.Reservation.Regret.Levels
open RCompress.LZ.Reservation.Regret.Levels.Trade
open RCompress.LZ.Reservation.Regret.Levels.Trade.Bits

def run : IO Unit := do
  IO.println "depth,horizons,queries,smallestParent,largestParent,ascentStepsAvoided"
  for k in [1,2,3,4,7,8,12,15,16,23,24,31,32,62,63,64,127] do
    let low := 2^k-1
    let high := 2^(k+1)-2
    let cases := if k ≤ 12 then List.range' low (high-low+1) else [low,low+1,(low+high)/2,high]
    let mut count := 0
    let mut small := high
    let mut large := 0
    let mut steps := 0
    for v in cases do
      for i in [0:k] do
        let j := Bits.index v i
        unless j == Trade.pivot Levels.twice v i && j < v do throw <| IO.userError "index"
        count := count+1
        small := min small j
        large := max large j
        steps := steps+i
    IO.println s!"{k},{cases.length},{count},{small},{large},{steps}"

end Experiments.NVPivotStudy
