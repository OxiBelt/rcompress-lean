import RCompress.Algorithms.Reservation.ProfileLookup

namespace Experiments.NVLookupStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Regret
open RCompress.LZ.Reservation.Regret.Levels
open RCompress.LZ.Reservation.Regret.Levels.Trade
open RCompress.LZ.Reservation.Regret.Levels.Trade.Bits

def run : IO Unit := do
  IO.println "v,queries,admitted,refused,distinct,minimumCost,maxCost"
  for v in [0,1,2,3,7,8,15,31,32,127,255,256,511,1024,32768,2^23,2^24-16,2^62-16] do
    let first := v-(v+1).log2
    let cases := if v ≤ 32768 then List.range (v+3) else [0,1,first-1] ++ List.range' first (v-first+3)
    let mut ns := []
    let mut high := 0
    let mut low := 0
    let mut yes := 0
    for g in cases do
      let parent := Bits.lookup v g
      unless parent.map (Bits.restore v) == solveLimit Levels.twice v g &&
          parent.isNone == decide (g < first) do throw <| IO.userError "request"
      if let some j := parent then
        unless ns.contains j do ns := j::ns
        let price := v+Inverse.Binary.price j
        unless price == (Bits.restore v j).sum do throw <| IO.userError "bill"
        high := max high price
        low := if yes == 0 then price else min low price
        yes := yes+1
    IO.println s!"{v},{cases.length},{yes},{cases.length-yes},{ns.length},{low},{high}"

end Experiments.NVLookupStudy
