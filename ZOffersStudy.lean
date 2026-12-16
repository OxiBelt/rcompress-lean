import RCompress.Formats.Zstd.Joint.ResidualFilter

open RCompress LZ LZ.Wave Joint Zstd Zstd.Joined Stored Stored.Compact

namespace ZOffersStudy

def test (v : Bytes) (id w depth : Nat) : IO Unit := do
  let r : Joined.Request := ⟨v,13,depth,w,24⟩
  let graph := r.work.restricted
  let c := Compact.program r
  let raw := r.work.solve c.tariff
  let cut := Compact.filtered r
  let one := (Stored.frontier raw).map view
  let two := (Stored.frontier cut).map view
  unless raw.length == cut.length && (raw.map Solution.price).all (cut.map Solution.price).contains &&
      one.length == two.length && one.all two.contains &&
      cut.all (fun x => x.run w r.work.cap [] == some v && (view x).1 == (body x.tokens).length) do
    throw <| IO.userError "replacement"
  let mut before := 0
  let mut after := 0
  let sel := Compact.selector r
  for i in [:v.length] do
    before := before+(graph.edges i).length
    after := after+(sel.edges i).length
  let changes := cut.countP (fun x => !raw.contains x)
  IO.println s!"{id},{v.length},{w},{depth},{before},{after},{raw.length},{one.length},{changes}"

end ZOffersStudy

def main : IO Unit := do
  IO.println "case,length,width,depth,old_edges,filtered_edges,fine,byte,changes"
  let data : List Bytes := [[0,1,0,1,0,0,1,0],List.replicate 12 1,
    (List.range 16).map (fun i => UInt8.ofNat (i%3)),
    (List.range 20).map (fun i => UInt8.ofNat ((i*i+i/7)%2))]
  for (v,id) in data.zipIdx do
    for w in [4,8] do
      for depth in [3,10] do ZOffersStudy.test v id w depth
