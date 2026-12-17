import RCompress.Algorithms.Reservation.PackedComparisons

namespace Experiments.NVTestStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Regret
open RCompress.LZ.Reservation.Regret.Levels
open RCompress.LZ.Reservation.Regret.Levels.Trade
open RCompress.LZ.Reservation.Regret.Levels.Trade.Bits

def run : IO Unit := do
  IO.println "depth,ceilings,efficient,supported,unsupported,withHidden,maximumHidden"
  for d in [0:14] do
    let mut n := 0
    let mut total := 0
    let mut misses := 0
    let mut largest := 0
    let mut notAll := 0
    for v in [2^d-1:2^(d+1)-1] do
      let rows := Bits.profile v
      let visible := rows.filter (fun q => Bits.check q rows)
      unless !visible.isEmpty && visible.head? == rows.head? &&
          visible.getLast? == rows.getLast? do throw <| IO.userError "endpoints"
      let hidden := rows.length-visible.length
      total := total+rows.length
      misses := misses+hidden
      largest := max largest hidden
      n := n+1
      if hidden > 0 then notAll := notAll+1
    IO.println s!"{d},{n},{total},{total-misses},{misses},{notAll},{largest}"

end Experiments.NVTestStudy
