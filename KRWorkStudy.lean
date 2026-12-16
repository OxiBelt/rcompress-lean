import RCompress.Formats.Zstd.Templates.Schedule.Robust.ExitWork

open RCompress Zstd Templates Templates.Schedule Templates.Schedule.Robust

def main : IO Unit := do
  IO.println "width,horizon,batches,blocks,ordinaryEdits,seedEdits,exitVisits,flatVisits,maximum"
  for n in [1,2,4,8,13,16,17] do
    let parts := (List.range 192).map fun i =>
      (List.range (17+i%42)).map (fun j => UInt8.ofNat (30+i%151+j%n))
    let edits := work (jobs parts)
    for h in [1,2,4,7,8,16,32,64,128,192] do
      let ps := divide h parts
      let w := extraWork 6 none ps
      let flat := 242*(ps.length-1)
      let hi := 32*parts.length+2*(ps.length-1)
      unless w.seeds ≤ ps.length-1 && w.checked ≤ flat && w.checked ≤ ps.length-1+edits &&
          edits+w.seeds+w.checked ≤ hi do throw <| IO.userError "work"
      IO.println s!"{n},{h},{ps.length},{parts.length},{edits},{w.seeds},{w.checked},{flat},{hi}"
