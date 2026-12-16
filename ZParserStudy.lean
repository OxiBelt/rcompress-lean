import RCompress.Formats.Zstd.Joint.PendingParser

open RCompress LZ LZ.Wave Zstd Zstd.Joined

namespace ZParserStudy

def test (v : Bytes) (id k : Nat) : IO Unit := do
  let r : Joined.Request := ⟨v,13,4,k+1,16⟩
  if ok : r.source.length ≤ 131072 then
    let n := v.length
    let edges := Pending.selector r ok
    let engine := Pending.engine r ok (Nat.succ_pos _) Pending.direct
    let ref := edges.build (n+1) (n+1)
    let new := engine.build edges (n+1) (n+1)
    let one := r.solve
    let two := Pending.solve r Pending.direct
    unless one.length == two.length &&
        (one.map Joint.Solution.price).all (two.map Joint.Solution.price).contains &&
        two.all (fun x => x.price == r.charge x.tokens && x.run r.width r.work.cap [] == some v) do
      throw <| IO.userError "equivalence"
    let mut old := 0
    let mut small := 0
    let mut before := 0
    let mut after := 0
    for i in [:n+1] do
      let a := ref.read [] (i+1)
      let b := new.read [] (i+1)
      let ord := Pending.order i
      unless a.all (fun x => b.any (fun y => ord.test y x)) do throw <| IO.userError "row"
      before := before+a.length
      after := after+b.length
      for t in edges.edges i do
        old := old+(ref.read [] (i+t.size+1)).length
        small := small+(new.read [] (i+t.size+1)).length
    IO.println s!"{id},{n},{k+1},{before},{after},{old},{small},{two.length}"
  else throw <| IO.userError "oversize"

end ZParserStudy

def main : IO Unit := do
  IO.println "case,length,width,same_rows,relaxed_rows,same_proposals,relaxed_proposals,solutions"
  let data : List Bytes := [[],[1,0,1,0,1],List.replicate 10 0,
    (List.range 14).map (fun i => UInt8.ofNat (i%3)),
    (List.range 18).map (fun i => UInt8.ofNat ((i*i+i/7)%2))]
  for (v,id) in data.zipIdx do
    for k in [1,3,7] do ZParserStudy.test v id k
