import RCompress.Algorithms.Reservation.MovingPrices

namespace Experiments.NVMoveStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Regret
open RCompress.LZ.Reservation.Regret.Levels
open RCompress.LZ.Reservation.Regret.Levels.Trade
open RCompress.LZ.Reservation.Regret.Levels.Trade.Bits

def run : IO Unit := do
  IO.println "k,queries,unchanged,advanced,sumGaps,largestJump"
  for k in [0,1,2,3,4,6,7,8,9,10,11,12,15,16,23,24,32,62,63,64,127] do
    let low := 2^(k+2)-1
    let mut stay := 0
    let mut total := 0
    let mut high := 0
    for x in [0:1024] do
      let v := low + x*2^(k+1)+x%7
      let a := Bits.index v k
      let b := Bits.index v (k+1)
      let bit := (v+1).testBit (k+1)
      unless b == a+(if bit then 0 else 2^k) do throw <| IO.userError "step"
      if a == b then stay := stay+1
      total := total+(b-a)
      high := max high (b-a)
    IO.println s!"{k},1024,{stay},{1024-stay},{total},{high}"

end Experiments.NVMoveStudy
