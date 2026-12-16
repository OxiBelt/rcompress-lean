import RCompress.Formats.Zstd.Reverse.OffsetTradeWitness
import RCompress.Formats.Zstd.Reverse.MergeFrontier

open RCompress LZ Wave Zstd Backward

def main : IO Unit := do
  IO.println "case,width,cap,paths,normal,assignments,efficient_paths,efficient_prices"
  let inputs : List Bytes := [[],Floor.Ten.source,Post.Gap.source,List.replicate 10 0,
    (List.range 11).map (fun i => UInt8.ofNat (i%2)),
    (List.range 15).map (fun i => UInt8.ofNat (i%4))]
  for (v,id) in inputs.zipIdx do
    for w in [3,8] do
      for cap in [0,3,8] do
        let r : Joined.Request := ⟨v,11,8,w,cap⟩
        let all := Post.paths r
        let normal := all.filter Anchor.normal
        let mut count := 0
        let mut records := []
        for ts in all do
          let opts := assignments initial (asks 0 ts)
          let prices := opts.map fun z => Floor.measure ts z.1
          count := count+opts.length
          let best := prices.min?.getD 0
          records := (ts,best,Post.cost r ts)::records
        let old := Joint.Oracle.pareto (records.map Prod.snd)
        let new := Joint.Oracle.pareto <| normal.map fun ts =>
          (Anchor.quote initial ts,Post.cost r ts)
        let survivors := records.filter fun x => old.contains x.2
        unless old.length == new.length && old.all new.contains &&
            survivors.all (fun x => Anchor.normal x.1) do throw <| IO.userError "exclusion"
        IO.println s!"{id},{w},{cap},{all.length},{normal.length},{count},{survivors.length},{new.length}"
