import RCompress.Formats.Zstd.Reverse.OffsetTradeWitness
import RCompress.Formats.Zstd.Reverse.AnchorScreen

open RCompress LZ Wave Zstd Backward Anchor

def main : IO Unit := do
  IO.println "case,width,all,explicit,safe,removed,fallback,optimal_paths"
  let inputs := [Floor.Ten.source,Post.Gap.source,List.replicate 9 1,
    (List.range 12).map (fun i => UInt8.ofNat (i%3)),
    (List.range 15).map (fun i => UInt8.ofNat (i%4))]
  for (v,id) in inputs.zipIdx do
    for w in [2,3,4,8] do
      let r := Joined.Request.full v 17 w
      let all := Post.paths r
      let explicitSet := Post.keep r
      let safe := Screen.candidates r
      let keys := all.map fun ts =>
        let prices := (assignments initial (asks 0 ts)).map fun z => Floor.measure ts z.1
        (prices.min?.getD 0,Post.cost r ts)
      let best := Joint.Oracle.pareto keys
      let useful := (all.zip keys).filterMap fun (ts,p) =>
        if best.contains p then some ts else none
      unless useful.all safe.contains && explicitSet.all safe.contains &&
          safe.length ≤ all.length do throw <| IO.userError "screen"
      let fallback := safe.countP (fun ts => (probe initial ts).isNone)
      IO.println s!"{id},{w},{all.length},{explicitSet.length},{safe.length},{all.length-safe.length},{fallback},{useful.length}"
