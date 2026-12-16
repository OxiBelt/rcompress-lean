import RCompress.Formats.Zstd.Templates.Schedule.PriceInduction

open RCompress Zstd.Templates.Schedule
def main : IO Unit := do
  IO.println "horizon,raw,common,marks,max_credit,worst_cost"
  let states := none :: (List.finRange 241).map some
  for n in [:31] do
    let js := (List.range n).map (fun k =>
      Job.mk (20+(k%15)) (21+(k%7)) (((List.finRange 241).drop ((k*7)%226)).take (1+k%16)))
    let f := solve js
    let mut maxGap := 0
    let mut worst := 0
    for s in states do
      let row := f.best s
      let delta := row.saved-f.common.saved
      unless row.saved ≤ baseline js && row.marks.length ≤ n && delta ≤ credit s do
        throw <| IO.userError "invariant"
      maxGap := max maxGap delta
      worst := max worst (baseline js-row.saved)
    IO.println s!"{n},{baseline js},{f.common.saved},{f.common.marks.length},{maxGap},{worst}"
