import RCompress.Formats.Zstd.Templates.Schedule.ScheduleVectors
import RCompress.Formats.Zstd.Templates.Schedule.HorizonPrice

open RCompress Zstd Templates Templates.Schedule

def main : IO Unit := do
  IO.println "workload,batches,blocks,optimal,batched,plain,regret,bound"
  for (row,k) in ([[spike 240],[spike 0,spike 5],[spike 120,spike 120],[spike 240,[0,255]],
      [List.replicate 128 65],[spike 240,spike 121,spike 0]] : Batches).zipIdx do
    for n in [0,1,2,3,7,17,43,99] do
      let bs := List.replicate n row
      let js := jobs bs.flatten
      let want := value none js
      let actual := bill none bs
      let cap := 14*(n-1)
      unless want ≤ actual && actual ≤ want+cap && actual ≤ baseline js do
        throw <| IO.userError "boundary"
      IO.println s!"{k},{n},{js.length},{want},{actual},{baseline js},{actual-want},{cap}"
