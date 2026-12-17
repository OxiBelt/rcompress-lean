import RCompress.Algorithms.Reservation.KnownHorizon

namespace Experiments.NTPowerStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Regret
open RCompress.LZ.Reservation.Regret.Levels

def run : IO Unit := do
  IO.println "depth,low,high,queries,firstPrefix,endpointCost,largestRegret"
  for k in [0,1,2,3,4,5,6,7,8,12,15,16,17,20,23,24,31,32,62,63,64,127] do
    let low := 2^k-1
    let high := 2^(k+1)-2
    let ns := if k ≤ 15 then List.range' low (high-low+1) else [low,(low+high)/2,high]
    let mut worst := 0
    for v in ns do
      let xs := Levels.emit Levels.twice v
      unless xs.sum+2*(k+1) == v+2^(k+1) && xs == Joint.schedule 2 3 1 v do
        throw <| IO.userError "closed"
      worst := max worst (v-k)
    IO.println s!"{k},{low},{high},{ns.length},{2^(k+1)-2*(k+1)},{(Levels.emit Levels.twice high).sum},{worst}"

end Experiments.NTPowerStudy
