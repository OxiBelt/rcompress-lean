import RCompress.Formats.Zstd.Templates.Schedule.WorstCase

open RCompress Zstd.Templates.Schedule Adverse

def main : IO Unit := do
  IO.println "horizon,groups,blocks,billedBytes,markers,exit"
  for h in [0,1,2,3,7,11,15,31] do
    for k in [1,2,3,5,7,19] do
      let bs := batches h k
      let js := jobs (row h)
      let marks := decisionAt none js
      let old := endAt none js
      let paid := bill none bs
      unless old.isNone && marks.isEmpty && paid == k*unitCost h && paid == baseline (jobs bs.flatten) do
        throw <| IO.userError "padding"
      let state := (old.map Fin.val).getD 241
      IO.println s!"{h+1},{k},{bs.flatten.length},{paid},{marks.length},{state}"
