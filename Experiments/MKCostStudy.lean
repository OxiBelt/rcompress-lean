import RCompress.Formats.Brotli.Builtin
import RCompress.Formats.Brotli.Snapshots.LookupBudget

namespace Experiments.MKCostStudy

open RCompress Brotli Brotli.Segment Brotli.Snapshots

open RCompress.Brotli.Snapshots.Palette

open RCompress.Brotli.Snapshots.Palette.Online

def run : IO Unit := do
  let some s := Brotli.standard | throw <| IO.userError "standard"
  let w := s.dict.words
  IO.println "length,words,cap,success,examined,discovery,relabel,upper"
  for n in [4:25] do
    let words := (List.range (population w.depths n)).map (w.fetch n)
    let vs := Palette.labels .compact words
    for k in [0,1,2,4,8,16] do
      let mut buf : Online.Buffer := {}
      let mut examined := 0
      let mut cost := 0
      let mut success := true
      for v in vs do
        examined := examined+1
        for c in buf.table do
          cost := cost+1
          if c == v then break
        match Online.add k buf v with
        | none =>
          success := false
          break
        | some after => buf := after
      let second := if success then buf.stream.toList.sum+vs.length else 0
      unless cost ≤ examined*k && success == (Online.build k vs).isSome &&
          cost == buf.comparisons+(if success then 0 else k) &&
          (!success || cost+buf.table.size == second) do throw <| IO.userError "cost"
      IO.println s!"{n},{vs.length},{k},{success},{examined},{cost},{second},{examined*k}"

end Experiments.MKCostStudy
