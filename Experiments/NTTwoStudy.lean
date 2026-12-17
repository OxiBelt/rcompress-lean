import RCompress.Algorithms.Reservation.ClosedMinimax

namespace Experiments.NTTwoStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Regret
open RCompress.LZ.Reservation.Regret.Levels

def run : IO Unit := do
  IO.println "k,ceiling,layers,lowerBoundary,upperBoundary,excess,writes,oracle"
  for k in [0,1,2,3,4,7,8,12,15,16,23,24,31,32,62,63,64,127] do
    for v in [2^k-1,2^k,2^k+1,2^(k+1)-2] do
      let h := (v+1).log2
      let xs := Levels.emit Levels.twice v
      let before := edge Levels.twice (h-1)
      let after := edge Levels.twice h
      let small := decide (v ≤ 8)
      unless xs.length == h && (v == 0 || (before < v && top xs.tail == before)) &&
          v ≤ after && after+2 == 2^(h+1) do throw <| IO.userError "level"
      if small then
        unless exhaustive (fixed 2 3 4) v == some xs && loss (fixed 2 3 4) v xs == v-h do
          throw <| IO.userError "oracle"
      IO.println s!"{k},{v},{h},{before},{after},{v-h},{xs.sum},{small}"

end Experiments.NTTwoStudy
