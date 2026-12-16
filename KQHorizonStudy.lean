import RCompress.Formats.Zstd.Templates.Schedule.HorizonWork

open RCompress Zstd Templates Templates.Schedule

def main : IO Unit := do
  IO.println "request,horizon,blocks,batches,peakBytes,peakMarks,editCount,initializedSlots"
  let xs := (List.range 4096).map (fun i => UInt8.ofNat (36*(i/500%6)+i%12))
  for n in [13,38,64,113,500,1024] do
    let chunks := pieces n xs
    for h in [1,2,3,4,8,13,64,1000] do
      let ps := divide h chunks
      let mut state : State := none
      let mut peak := 0
      let mut marks := 0
      let mut edits := 0
      for p in ps do
        let js := jobs p
        let ms := decisionAt state js
        edits := edits+touches js
        state := exitState state ms
        peak := max peak p.flatten.length
        marks := max marks ms.length
      unless edits == touches (jobs chunks) && peak ≤ h*n && marks ≤ h do
        throw <| IO.userError "resident"
      IO.println s!"{n},{h},{chunks.length},{ps.length},{peak},{marks},{edits},{241*ps.length}"
