import RCompress.Algorithms.Reservation.PowerMarginal

namespace Experiments.NVEdgeStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Regret
open RCompress.LZ.Reservation.Regret.Levels
open RCompress.LZ.Reservation.Regret.Levels.Trade
open RCompress.LZ.Reservation.Regret.Levels.Trade.Bits

def run : IO Unit := do
  IO.println "k,targets,changing,duplicates,delta,unitCost,additional"
  for k in [0,1,2,3,4,5,6,7,8,11,15,18,23,24,31,32,62,63,64,127] do
    let mut moved := 0
    let mut hidden := 0
    let mut total := 0
    for n in [0:256] do
      let v := 2^(k+2)-1+n*2^(k+1)+n%5
      let j := Bits.index v k
      let r := Bits.index v (k+1)
      let old := Levels.fee Levels.twice j
      let new := Levels.fee Levels.twice r
      if (v+1).testBit (k+1) then
        unless j == r && old == new do throw <| IO.userError "repeat"
        hidden := hidden+1
      else
        unless r == j+2^k && new+1 == old+2^(k+1) do throw <| IO.userError "marginal"
        moved := moved+1
      total := total+(new-old)
    IO.println s!"{k},256,{moved},{hidden},{2^k},{2^(k+1)-1},{total}"

end Experiments.NVEdgeStudy
