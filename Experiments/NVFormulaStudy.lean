import RCompress.Algorithms.Reservation.ClosedCount

namespace Experiments.NVFormulaStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Regret
open RCompress.LZ.Reservation.Regret.Levels
open RCompress.LZ.Reservation.Regret.Levels.Trade
open RCompress.LZ.Reservation.Regret.Levels.Trade.Bits

def run : IO Unit := do
  IO.println "depth,low,high,queries,computed,actual,expandedEvents"
  for k in [0,1,2,3,4,5,6,7,8,9,10,11,12,16,23,24,31,32,62,63,64,127] do
    let low := 2^k-1
    let high := 2^(k+1)-2
    let ns := if k ≤ 10 then List.range' low (high-low+1) else
      [low,low+1,low+7,(low+high)/2,high-13,high-1,high]
    let mut expected := 0
    let mut actual := 0
    let mut count := 0
    for v in ns do
      let size := Bits.cardinality v
      let paths := Trade.frontier Levels.twice v
      unless paths.length == size && 0 < size && size ≤ max 1 k do throw <| IO.userError "size"
      expected := expected+size
      actual := actual+paths.length
      count := count+(paths.map List.length).sum
    IO.println s!"{k},{low},{high},{ns.length},{expected},{actual},{count}"

end Experiments.NVFormulaStudy
