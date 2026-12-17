import RCompress.Algorithms.Reservation.FullFrontiers

namespace Experiments.NVWindowStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Regret
open RCompress.LZ.Reservation.Regret.Levels
open RCompress.LZ.Reservation.Regret.Levels.Trade
open RCompress.LZ.Reservation.Regret.Levels.Trade.Bits

def run : IO Unit := do
  IO.println "horizon,choices,grid,everOptimal,invisibleOnGrid,lowest,highest,firstOnly,lastOnly"
  for v in [0,1,2,3,7,31,32,55,56,119,120,257,1024,32768,2^23,2^24-16,2^62-16] do
    let rows := Bits.profile v
    let mut picked := []
    let mut first := 0
    let mut last := 0
    let some a := rows.head? | throw <| IO.userError "zero"
    let some b := rows.getLast? | throw <| IO.userError "empty"
    for r in [0:33] do
      for s in [0:33] do
        if r+s == 0 then continue
        let price := Bits.weight r s
        let some best := (rows.map price).min? | throw <| IO.userError "no minimum"
        let winners := rows.filter (fun q => price q == best)
        if winners == [a] then first := first+1
        if winners == [b] then last := last+1
        for q in winners do
          unless picked.contains q do picked := q::picked
    if v == Bits.window then
      unless picked.length == 2 && picked.contains a && picked.contains b do
        throw <| IO.userError "interior"
    IO.println s!"{v},{rows.length},1088,{picked.length},{rows.length-picked.length},{a.writes},{b.writes},{first},{last}"

end Experiments.NVWindowStudy
