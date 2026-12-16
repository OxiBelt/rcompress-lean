import RCompress.Formats.Zstd.Joint.PrefixRelaxation

open RCompress LZ Wave Zstd Zstd.Joined Stored Compact

def main : IO Unit := do
  IO.println "case,source,width,equality_labels,feasible_labels,fewer_rows,decisions"
  let cases : List Bytes := [List.replicate 9 1,(List.range 12).map (fun i => UInt8.ofNat (i%3)),
    (List.range 13).map (fun i => UInt8.ofNat ((i+i/4)%2))]
  for (v,id) in cases.zipIdx do
    for w in [4,8] do
      let r : Joined.Request := ⟨v,13,3,w,24⟩
      let u := Alphabet.single v
      let n := v.length
      let tab := (Compact.selector r).build (n+1) (n+1)
      let mut total := 0
      let mut small := 0
      let mut strict := 0
      let mut tests := 0
      for i in [:n+1] do
        let old := tab.read [] (i+1)
        let (kept,trace) := (Compact.Context.ordered.order u).audit old
        tests := tests+trace.length
        unless old.all (fun x => kept.any (fun y => Compact.Context.ordered.test u y x)) do
          throw <| IO.userError "coverage"
        for m in [Compact.Context.grid,Compact.Context.projected,Compact.Context.direct] do
          unless kept == (m.order u).prune old do throw <| IO.userError "agreement"
        total := total+old.length
        small := small+kept.length
        if old.length > kept.length then strict := strict+1
      IO.println s!"{id},{n},{w},{total},{small},{strict},{tests}"
