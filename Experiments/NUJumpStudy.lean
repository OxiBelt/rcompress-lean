import RCompress.Algorithms.Reservation.PriceJump

namespace Experiments.NUJumpStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Regret
open RCompress.LZ.Reservation.Regret.Levels
open RCompress.LZ.Reservation.Regret.Levels.Trade

def run : IO Unit := do
  IO.println "family,m,through,one,fullDepth,totalGain,lastFee"
  for (label,k,s) in [("binary",2,Levels.twice),("unit",1,constantIncrease 0),
      ("fixed",7,constantIncrease 6),("fixed",127,constantIncrease 126)] do
    let mut one := 0
    let mut peak := 0
    let mut sum := 0
    for i in [0:1024] do
      let g := gain s i
      unless g > 0 && Levels.fee s i+g == Levels.fee s (i+1) &&
          g ≤ Levels.depth s (i+1) do throw <| IO.userError "difference"
      if g == 1 then one := one+1
      if g == Levels.depth s (i+1) then peak := peak+1
      sum := sum+g
    unless sum == Levels.fee s 1024 do throw <| IO.userError "telescoping"
    IO.println s!"{label},{k},1024,{one},{peak},{sum},{Levels.fee s 1024}"

end Experiments.NUJumpStudy
