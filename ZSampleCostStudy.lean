import RCompress.Formats.Zstd.Joint.SampleBound

open RCompress Zstd.Joined Stored Compact Box Compact.Context

def main : IO Unit := do
  IO.println "horizon,cases,probes,filters,survivors,triples,max_probes,max_filters,max_slots"
  for i in [0,3,4,8,32,64,256,4096,65536,131072] do
    let mut probes := 0
    let mut tests := 0
    let mut later := 0
    let mut triples := 0
    let mut maxReads := 0
    let mut maxFilters := 0
    let mut maxSlots := 0
    let data := [(0,1,0),(1,2,1),(2,125,15),(31,126,16),(32,127,21),
      (128,128,63),(4095,30000,65535),(4096,32511,128)]
    let rows := data.map fun (l,c,p) =>
      (⟨⟨i,.pending 0 1 p (c == 1),classify false i l c⟩,[],0⟩ : Box.Ledger)
    for x in rows do
      for y in rows do
        let work := measured false i x {y with bits := 64}
        unless work.probes ≤ 81 && work.tests ≤ 380 && work.retained ≤ work.tests &&
            work.triples ≤ 1095 do throw <| IO.userError "budget"
        probes := probes+work.probes
        tests := tests+work.tests
        later := later+work.retained
        triples := triples+work.triples
        maxReads := max maxReads work.probes
        maxFilters := max maxFilters work.tests
        maxSlots := max maxSlots work.triples
    IO.println s!"{i},{rows.length^2},{probes},{tests},{later},{triples},{maxReads},{maxFilters},{maxSlots}"
