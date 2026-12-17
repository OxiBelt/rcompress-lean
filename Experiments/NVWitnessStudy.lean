import RCompress.Algorithms.Reservation.SupportWitness

namespace Experiments.NVWitnessStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Regret
open RCompress.LZ.Reservation.Regret.Levels
open RCompress.LZ.Reservation.Regret.Levels.Trade
open RCompress.LZ.Reservation.Regret.Levels.Trade.Bits

def run : IO Unit := do
  IO.println "v,points,weightPairs,optimalIncidences,certificates,largestNumerator,largestDenominator"
  for v in [0,1,3,7,8,15,31,55,119,127,255,256,1024,32768,2^23,2^24-16,2^62-16] do
    let rows := Bits.profile v
    let mut wins := 0
    let mut found := 0
    let mut high := 0
    let mut low := 0
    for a in [0:17] do
      for b in [0:17] do
        if a+b == 0 then continue
        let w := (a,b)
        let some cheapest := (rows.map (Bits.weight a b)).min? | throw <| IO.userError "nonempty"
        for q in rows do
          if Bits.weight a b q != cheapest then continue
          wins := wins+1
          let candidate := (endpoints q rows).find? fun r =>
            0 < r.1+r.2 && decide (Bits.prior r w) &&
            rows.all (fun z => !(decide (z.writes < q.writes)) || decide (Bits.prior (turn q z) r))
          let some r := candidate | throw <| IO.userError "lower endpoint"
          unless rows.all (fun z => decide (prefers r q z)) do throw <| IO.userError "objective"
          high := max high r.2
          low := max low r.1
          found := found+1
    IO.println s!"{v},{rows.length},288,{wins},{found},{high},{low}"

end Experiments.NVWitnessStudy
