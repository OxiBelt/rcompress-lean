import RCompress.Formats.Zstd.Joint.ContextProfile

open RCompress LZ LZ.Wave Zstd Zstd.Joined Stored Compact

namespace ZStatsStudy

def test (v : Bytes) (id width : Nat) : IO Unit := do
  let r : Joined.Request := ⟨v,17,3,width+1,24⟩
  if small : r.source.length ≤ 131072 then
    let n := v.length
    let sel := Compact.selector r
    let chosen := boxes.engine r small (Nat.succ_pos _)
    let same := sel.build (n+1) (n+1)
    let reduce := chosen.build sel (n+1) (n+1)
    let base := (Stored.frontier (Compact.filtered r)).map view
    let new := boxes.search r
    unless base.length == new.length && new.all (fun y =>
        base.contains (view y) && y.run r.width r.work.cap [] == some v) do
      throw <| IO.userError "prices"
    let mut before := 0
    let mut after := 0
    let mut oldInput := 0
    let mut newInput := 0
    let mut checks := 0
    let mut corners := 0
    let mut probes := 0
    for i in [:n] do
      let old := same.read [] (i+1)
      let kept := reduce.read [] (i+1)
      let prev := sel.expand i (fun j => same.read [] (j+1))
      let next := sel.expand i (fun j => reduce.read [] (j+1))
      let (actual,pairs) := (chosen.order i).audit next
      unless kept == actual do throw <| IO.userError "order"
      before := before+old.length
      after := after+kept.length
      oldInput := oldInput+prev.length
      newInput := newInput+next.length
      checks := checks+pairs.length
      for (x,y) in pairs do
        if !(decide (Direct.Back.Better x.back y.back)) then continue
        let a := x.code.state
        let b := y.code.state
        if a.late.done != b.late.done then continue
        corners := corners+1
        let t := litKind (Alphabet.single v)
        let s := Kind.sequences
        probes := probes + (t.meter.trials (t.witness a.key.lit) i).length +
          (s.meter.trials (s.witness a.key.seq) (i/3)).length +
          (Pending.Merge.scan i a.late b.late).length
    IO.println s!"{id},{n},{r.width},{before},{after},{oldInput},{newInput},{checks},{corners},{probes},{new.length}"
  else throw <| IO.userError "oversize"

end ZStatsStudy

def main : IO Unit := do
  IO.println "case,n,width,equal_retained,box_retained,equal_candidates,box_candidates,comparisons,corner_calls,factor_probes,answers"
  let cases : List Bytes := [List.replicate 12 0,(List.range 15).map (fun k => UInt8.ofNat (k%4)),
    (List.range 20).map (fun i => UInt8.ofNat ((i*i+i/7)%2)),
    (List.range 24).map (fun i => UInt8.ofNat (i/8)),
    (List.range 28).map (fun i => UInt8.ofNat ((i+i/9)%3))]
  for (v,id) in cases.zipIdx do
    for w in [3,7] do ZStatsStudy.test v id w
