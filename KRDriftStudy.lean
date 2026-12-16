import RCompress.Formats.Zstd.Templates.Schedule.Robust.NestedLoss
import RCompress.Formats.Zstd.Templates.Schedule.Robust.CreditGrowth

open RCompress Zstd Templates Templates.Schedule Templates.Schedule.Robust

def main : IO Unit := do
  IO.println "credit,entries,paidMore,equal,less,largestExtra"
  for s in none::([0,2,5,10,19,32,50,79,122,188] : List Origin).map some do
    let mut over := 0
    let mut even := 0
    let mut worst := 0
    for a in List.finRange 241 do
      for n in [15,18,19,20,21,23,25,26,29,30,31,34,38,39,40] do
        let js := [job (Nested.intervalChunk a.val (a.val+15) n)]
        let q := withLimit s js 6
        let next := credit (exitState s q.marks)
        let plain := baseline js
        unless q.cost < plain || (q.cost == plain && credit s == next) ||
            2*q.cost+credit s < 2*plain+next do throw <| IO.userError "drift"
        if q.cost > plain then over := over+1
        if q.cost == plain then even := even+1
        worst := max worst (q.cost-plain)
    IO.println s!"{credit s},3615,{over},{even},{3615-over-even},{worst}"
