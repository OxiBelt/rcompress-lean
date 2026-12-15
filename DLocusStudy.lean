import RCompress.Formats.Container.PointerRelease

open RCompress RCompress.Container RCompress.Container.Placement RCompress.Container.Placement.Batch
open RCompress.Container.Placement.Batch.Stamps

def main : IO Unit := do
  IO.println "chunks,lists,cuts,repeated_metadata_lists,stamp_count,growth_events"
  for k in [0:6] do
    let mut rows := 0
    let mut cuts := 0
    let mut repeatLists := 0
    let mut stamps := 0
    let mut growthCount := 0
    for ps in casesAt k do
      let cs := Builder.rows ps
      let records := catalog cs
      if (firstAt k cs).isSome then repeatLists := repeatLists+1
      unless records.length ≤ (cs.filterMap Located.entry).length+1 do
        throw <| IO.userError "records"
      rows := rows+1
      stamps := stamps+records.length
      growthCount := growthCount+(marks records).length
      for j in [0:k+1] do
        unless check ps j do throw <| IO.userError "repeat or entry"
        cuts := cuts+1
    IO.println s!"{k},{rows},{cuts},{repeatLists},{stamps},{growthCount}"
