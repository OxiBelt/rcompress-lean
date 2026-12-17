import RCompress.Formats.Shared.Search.Trade.PolicyOutputs

namespace Experiments.MAWriteStudy

open RCompress Brotli Shared Shared.Search Shared.Search.Share Shared.Search.Trade

def run : IO Unit := do
  let some s := Brotli.standard | throw <| IO.userError "standard"
  let f : Shared.File := {lz := []}
  let d := s.dict
  let probes := [4,6,8,12,16,20,24].flatMap fun n =>
    let w := (Shared.Search.band d n).size
    [0,w-1,3*w+1,9*w,d.capacity n-1].filterMap (d.get n)
  let trained := probes.take 12
  let samples := probes ++ [[],List.replicate 542 33]
  let ref := Share.index (Share.static .project) s f
  let expected := samples.map ref.write
  for n in [4:25] do
    unless (Share.atBase (Share.static .project) n d).ask (List.replicate n 255) == none do
      throw <| IO.userError "miss vector"
  IO.println "cap,setupWeight,queryWeight,totalSetup,totalQuery,reservation,peakBank,success,bytes"
  for cap in [0,69631,69632,208896,1048576,4194304] do
    for (x,y) in [(0,1),(1,1),(4,1)] do
      let stored := Frozen.store trained cap (preference x y) s f
      let ix := stored.view
      let mut setup := 0
      let mut queries := 0
      let mut bits := 0
      let mut peak := 0
      for row in stored.rows do
        let cost := row.billed
        unless cost.bits ≤ cap do throw <| IO.userError "limit"
        setup := setup+cost.setup
        queries := queries+cost.work
        bits := bits+cost.bits
        peak := max peak cost.bits
      let mut ok := 0
      let mut bytes := 0
      for (out,original) in samples.zip expected do
        let word := ix.write out
        unless word == original do throw <| IO.userError "wire"
        if let some data := word then
          unless Brotli.decompress s out.length data == some out do throw <| IO.userError "replay"
          ok := ok+1
          bytes := bytes+data.length
      IO.println s!"{cap},{x},{y},{setup},{queries},{bits},{peak},{ok},{bytes}"

end Experiments.MAWriteStudy
