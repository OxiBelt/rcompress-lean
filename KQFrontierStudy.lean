import RCompress.Formats.Zstd.Templates.Schedule.TightHorizon
import RCompress.Formats.Zstd.Templates.Schedule.HorizonFrontier

open RCompress Zstd Templates Templates.Schedule

def main : IO Unit := do
  let inputs : List (String × Bytes) := [
    ("ties",(List.replicate 24 Tie.xs).flatten),
    ("spaced",(Adverse.input 2 8).flatten),
    ("runs",List.replicate 912 88),
    ("narrow",(List.range 912).map (fun i => UInt8.ofNat (97+i%10))),
    ("wide",(List.range 912).map (fun i => UInt8.ofNat (79*i+153))),
    ("shift",(List.range 912).map (fun i => UInt8.ofNat (90*(i/114%3)+i%13)))]
  let widths := [16,19,37,38,39,57,76,114,152,228,456,912]
  let horizons := [1,2,3,4,7,12,64]
  IO.println "workload,block,horizon,wire,peakInput,slotStores,ofWhichEdits,frontier"
  for (name,xs) in inputs do
    let samples := widths.flatMap fun n => horizons.map fun h => Schedule.profile n h xs
    let targets := pareto samples
    unless !targets.isEmpty do throw <| IO.userError "empty frontier"
    for s in samples do
      let wire := buffered s.horizon s.width xs
      unless s.bytes == wire.length && s.retained ≤ s.horizon*s.width &&
          (targets.contains s || targets.any (fun t => decide (Better t s))) &&
          readSeriesFast (Group.profile .rfc) xs.length wire == some xs do
        throw <| IO.userError s!"{name} {s.width} {s.horizon}"
      IO.println s!"{name},{s.width},{s.horizon},{s.bytes},{s.retained},{s.stores},{s.edits},{targets.contains s}"
