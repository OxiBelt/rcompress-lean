import RCompress.Algorithms.Reservation.CompleteOracle
import RCompress.Algorithms.Reservation.GrowthPrefix

namespace Experiments.NWPhaseStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Buffer

def run : IO Unit := do
  IO.println "ceiling,plans,partitions,queries,active,billed,overlaps"
  for v in [0:12] do
    let all := schedules v
    let mut cuts := 0
    let mut tests := 0
    let mut accepted := 0
    let mut billed := 0
    let mut overlaps := 0
    for xs in all do
      cuts := cuts+xs.length+1
      for n in [0:v+1] do
        let mut count := 0
        for i in [0:xs.length+1] do
          let ys := xs.drop i
          tests := tests+1
          let live := if ys.isEmpty then n == 0 else decide (top ys.tail < n ∧ n ≤ top ys)
          if live then
            count := count+1
            unless current ys == atDemand n ys && current ys == atDemand n xs do
              throw <| IO.userError "charge"
            billed := billed+(current ys).writes
        unless count == 1 do throw <| IO.userError "partition"
        accepted := accepted+count
        if count > 1 then overlaps := overlaps+1
    IO.println s!"{v},{all.length},{cuts},{tests},{accepted},{billed},{overlaps}"

end Experiments.NWPhaseStudy
