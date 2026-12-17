import RCompress.Algorithms.Reservation.LastOfLevel

namespace Experiments.NTJoinStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Regret
open RCompress.LZ.Reservation.Regret.Levels

def run : IO Unit := do
  IO.println "family,parameter,steps,capacity,depth,checked,nextDepth"
  for (tag,m,s) in [("doubling",2,Levels.twice),("fixed",3,constantIncrease 2),
      ("fixed",17,constantIncrease 16),("fixed",257,constantIncrease 256)] do
    for k in [0,1,2,3,4,5,6,7,8,15,16,31,63,64,127] do
      let v := edge s k
      let mut cases := 0
      for y in [0,1,2,v/2,v-1,v,v+1,v+2,v+3] do
        unless decide (Levels.depth s y ≤ k) == decide (y ≤ v) do
          throw <| IO.userError "edge"
        cases := cases+1
      unless Levels.depth s v == k do throw <| IO.userError "depth"
      IO.println s!"{tag},{m},{k},{v},{Levels.depth s v},{cases},{Levels.depth s (v+1)}"

end Experiments.NTJoinStudy
