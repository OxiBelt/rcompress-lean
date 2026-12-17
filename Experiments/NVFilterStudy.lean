import RCompress.Algorithms.Reservation.BitPositions

namespace Experiments.NVFilterStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Regret
open RCompress.LZ.Reservation.Regret.Levels
open RCompress.LZ.Reservation.Regret.Levels.Trade
open RCompress.LZ.Reservation.Regret.Levels.Trade.Bits

def run : IO Unit := do
  IO.println "k,ceilings,totalPositions,checks,one,remaining"
  for d in [0,1,2,3,4,5,6,7,8,9,10,11,12,15,23,24,62,63,64,127] do
    let values := List.range' (2^d-1) (min 384 (2^d))
    let mut count := 0
    let mut total := 0
    let mut single := 0
    for v in values do
      let masks := Bits.positions v
      let js := Bits.parents v
      let direct := Trade.cuts Levels.twice v
      unless masks == direct && js == direct.map (Trade.pivot Levels.twice v) do
        throw <| IO.userError "parents"
      if v > 0 then
        unless masks.contains (d-1) do throw <| IO.userError "last"
      count := count+d
      total := total+masks.length
      if masks.length == 1 then single := single+1
    IO.println s!"{d},{values.length},{total},{count},{single},{values.length-single}"

end Experiments.NVFilterStudy
