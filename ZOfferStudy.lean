import RCompress.Formats.Zstd.Joint.ExplicitOffers

open RCompress LZ LZ.Wave Joint Zstd Zstd.Joined

namespace ZOfferStudy

def test (v : Bytes) (id w depth : Nat) : IO Unit := do
  let r : Joined.Request := ⟨v,17,depth,w,32⟩
  let graph := r.work.restricted
  let sel := Joined.Offsets.selector graph (Nat.le_refl _) w r.work.cap
  let raw := r.solve
  let cut := Joined.Offsets.trimmed r
  unless raw.length == cut.length && (raw.map Solution.price).all (cut.map Solution.price).contains &&
      cut.all (fun x => x.run w r.work.cap [] == some v) do throw <| IO.userError "subset"
  let mut before := 0
  let mut after := 0
  for i in [:v.length] do
    before := before+(graph.edges i).length
    after := after+(sel.edges i).length
  let changes := cut.countP (fun x => !raw.contains x)
  IO.println s!"{id},{w},{depth},{before},{after},{cut.length},{changes}"

end ZOfferStudy

def main : IO Unit := do
  IO.println "case,width,depth,full_edges,retained,prices,changed"
  let data : List Bytes := [[],[0,1,0,1,0,0,1,0],List.replicate 12 1,
    (List.range 16).map (fun i => UInt8.ofNat (i%3)),
    (List.range 21).map (fun i => UInt8.ofNat ((i*i+i/7)%2))]
  for (v,id) in data.zipIdx do
    for w in [2,4,8] do
      for depth in [1,4,8] do ZOfferStudy.test v id w depth
