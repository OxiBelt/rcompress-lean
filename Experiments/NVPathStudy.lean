import RCompress.Algorithms.Reservation.IndexedPolicy

namespace Experiments.NVPathStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Regret
open RCompress.LZ.Reservation.Regret.Levels
open RCompress.LZ.Reservation.Regret.Levels.Trade
open RCompress.LZ.Reservation.Regret.Levels.Trade.Bits

def run : IO Unit := do
  IO.println "v,thresholds,queries,refused,outside,found,distinctParents"
  for v in [0,1,2,3,7,8,15,16,31,32,127,255,256,511,1024,32768,2^23,2^24-16,2^62-16,2^127] do
    let d := (v+1).log2
    let first := v-d
    let cases := [0,first-1] ++ List.range' first (v-first+3)
    let mut total := 0
    let mut missing := 0
    let mut outside := 0
    let mut parents := []
    for g in cases do
      let solution := (solveLimit Levels.twice v g).map List.reverse
      if let some j := Bits.lookup v g then
        unless parents.contains j do parents := j::parents
      for i in [0:d+3] do
        let evt := Bits.request v g i
        unless evt == solution.map (fun xs => xs[i]?) do throw <| IO.userError "chronological"
        total := total+1
        if evt.isNone then missing := missing+1
        if evt == some none then outside := outside+1
    IO.println s!"{v},{cases.length},{total},{missing},{outside},{total-missing-outside},{parents.length}"

end Experiments.NVPathStudy
