import RCompress.Formats.Zstd.Joint.PrefixPolicy

open RCompress LZ Wave Zstd Zstd.Joined Stored Compact Box Compact.Context

namespace ZSwitchContextStudy

def filters (i : Nat) (t : Table) (credit : Int) : List Peak → Nat
  | [] => 0
  | l::ls =>
    let pass := Compact.Context.project i {t with ls := [l]} credit
    t.cs.length + t.ps.length + if pass then filters i t credit ls else 0

def test (v : Bytes) (id k : Nat) : IO Unit := do
  let n := v.length
  let r : Joined.Request := ⟨v,17,3,k+1,24⟩
  if small : r.source.length ≤ 131072 then
    let u := Alphabet.single v
    let wide := Nat.succ_pos k
    let old := (boxes.engine r small wide).build (Compact.selector r) (n+1) (n+1)
    let alg := Compact.Context.mixed 16
    let solver := alg.engine r small wide
    let candidates := Compact.Context.selector r
    let new := solver.build candidates (n+1) (n+1)
    let mut initial := 0
    let mut reduced := 0
    let mut before := 0
    let mut after := 0
    let mut all := 0
    let mut late := 0
    let mut direct := 0
    let mut sweep := 0
    let mut hybrid := 0
    let mut factors := 0
    for i in [:n] do
      let row := new.read [] (i+1)
      let a := (Compact.selector r).expand i (fun j => old.read [] (j+1))
      let b := candidates.expand i (fun j => new.read [] (j+1))
      let (kept,pairs) := (solver.order i).audit b
      unless row == kept do throw <| IO.userError "trace"
      initial := initial+(old.read [] (i+1)).length
      reduced := reduced+row.length
      before := before+a.length
      after := after+b.length
      all := all+pairs.length
      for (x,y) in pairs do
        if !decide (Direct.Back.Better x.back y.back) || x.code.state == y.code.state ||
            i < 4 || !Compact.Context.accept u i x.code y.code then continue
        let t := Compact.Context.cache u i x.code y.code
        let credit := difference x.code y.code
        let plain := filters i t credit t.ls
        let ordered := t.ls.length*t.cs.length + Sweep.sorting (Sweep.limits i t) +
          (Sweep.check i t credit).2
        late := late+1
        factors := factors+t.ls.length+t.cs.length+t.ps.length
        direct := direct+plain
        sweep := sweep+ordered
        hybrid := hybrid+(if i < 16 then plain else ordered)
    let now := alg.search r
    let prior := (boxes.search r).map Stored.view
    unless now.length == prior.length && now.all (fun x => prior.contains (Stored.view x)) &&
        now == Compact.Context.ordered.search r do throw <| IO.userError "coverage"
    IO.println s!"{id},{n},{k+1},{initial},{reduced},{before},{after},{all},{late},{factors},{direct},{sweep},{hybrid},{now.length}"
  else throw <| IO.userError "oversize"

end ZSwitchContextStudy

def main : IO Unit := do
  IO.println "case,n,width,box_rows,feasible_rows,box_proposals,feasible_proposals,order_calls,table_calls,entries,projected,ordered,cut16,prices"
  let data : List Bytes := [List.replicate 12 0,(List.range 15).map (fun k => UInt8.ofNat (k%4)),
    (List.range 20).map (fun i => UInt8.ofNat ((i*i+i/7)%2)),
    (List.range 24).map (fun i => UInt8.ofNat (i/8)),
    (List.range 28).map (fun i => UInt8.ofNat ((i+i/9)%3)),
    (List.range 48).map (fun i => UInt8.ofNat ((i*i+i/7)%2)),
    (List.range 80).map (fun i => UInt8.ofNat ((i+i/9)%3))]
  for (v,id) in data.zipIdx do
    for w in [3,7] do ZSwitchContextStudy.test v id w
