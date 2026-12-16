import RCompress.Formats.Zstd.Templates.Schedule.SpacedOptimum

open RCompress Zstd.Templates.Schedule Adverse

def main : IO Unit := do
  IO.println "blocksPerBatch,batches,marks,globalCost,windowCost,regret,cap"
  for h in [0,1,2,5,7,11,15,31,63] do
    for k in [1,2,3,7,13,19] do
      let js := jobs (input h k)
      let marks := decisionAt none js
      let oracle := value none js
      let paid := bill none (batches h k)
      unless oracle+14*(k-1) == paid && marks.length == (if k == 1 then 0 else k) do
        throw <| IO.userError "worst case"
      IO.println s!"{h+1},{k},{marks.length},{oracle},{paid},{paid-oracle},{14*(k-1)}"
