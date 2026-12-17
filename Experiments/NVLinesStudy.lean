import RCompress.Algorithms.Reservation.ExactSupport

namespace Experiments.NVLinesStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Regret
open RCompress.LZ.Reservation.Regret.Levels
open RCompress.LZ.Reservation.Regret.Levels.Trade
open RCompress.LZ.Reservation.Regret.Levels.Trade.Bits

def run : IO Unit := do
  IO.println "v,efficient,grid,exactlySupported,missedByGrid,unsupported,availableEndpoints"
  for v in [0,1,2,3,7,31,32,55,56,119,120,257,1024,32768,2^23,2^24-16,2^62-16] do
    let rows := Bits.profile v
    let mut grid := 0
    let mut proven := 0
    let mut compared := 0
    for q in rows do
      let exact := Bits.check q rows
      let mut visible := false
      for a in [0:33] do
        for b in [0:33] do
          if a+b == 0 then continue
          if rows.all (fun z => decide (prefers (a,b) q z)) then
            visible := true
            break
        if visible then break
      if visible && !exact then throw <| IO.userError "lost"
      if visible then grid := grid+1
      if exact then proven := proven+1
      compared := compared+(endpoints q rows).length
    IO.println s!"{v},{rows.length},{grid},{proven},{proven-grid},{rows.length-proven},{compared}"

end Experiments.NVLinesStudy
