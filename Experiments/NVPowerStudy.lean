import RCompress.Algorithms.Reservation.GrowthShifts

namespace Experiments.NVPowerStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Regret
open RCompress.LZ.Reservation.Regret.Levels
open RCompress.LZ.Reservation.Regret.Levels.Trade
open RCompress.LZ.Reservation.Regret.Levels.Trade.Bits

def run : IO Unit := do
  IO.println "width,v,depth,rounds,shiftedParents,recovered"
  for k in [0,1,2,3,4,7,8,13,15,16,23,24,32,62,63,64,127] do
    for v in [2^k-1,2^k,2^k+1,2^(k+1)-2,2^k+2^(k/2)] do
      let d := Levels.depth Levels.twice v
      let mut seen := 0
      for i in [0:d+1] do
        let x := down Levels.twice i v
        let z := up Levels.twice i x
        unless x+1 == (v+1) >>> i && z+2 == (x+2) <<< i && v ≤ z do
          throw <| IO.userError "composition"
        seen := seen+1
      IO.println s!"{k},{v},{d},{d+1},{seen},{up Levels.twice d 0}"

end Experiments.NVPowerStudy
