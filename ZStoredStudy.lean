import RCompress.Formats.Zstd.Joint.StoredSearch

open RCompress LZ LZ.Wave Zstd Zstd.Joined Stored

namespace ZStoredStudy

def test (v : Bytes) (id w : Nat) : IO Unit := do
  let r := Joined.Request.full v 17 w
  let high := r.work.solve (ref r).tariff
  let selected := Stored.frontier high
  let vals := selected.map view
  let raw := LZ.enumerate Group.limits [] v
  let baseline := Joint.Oracle.pareto (raw.map (fun ts =>
    ((body ts).length,(Direct.plan w (Shortcut.program r.work.cap ts)).length)))
  unless vals.length == baseline.length && baseline.all vals.contains &&
      selected.all (fun y => (view y).1 == (body y.tokens).length &&
        y.run w r.work.cap [] == some v) do throw <| IO.userError "physical optimum"
  let best := ((vals.map Prod.fst).min?).getD 0
  let clean := r.solve
  let prior := ((clean.map fun x => (body x.tokens).length).min?).getD 0
  let issues := ((vals.map Prod.snd).min?).getD 0
  IO.println s!"{id},{v.length},{w},{raw.length},{high.length},{vals.length},{best},{prior},{issues}"

end ZStoredStudy

def main : IO Unit := do
  IO.println "workload,n,width,paths,fine_prices,byte_prices,best_body,bit_front_best,least_issues"
  let data : List Bytes := [[],[1],[0,1,0,1,0,1],List.replicate 6 0,
    [0,1,0,1,0,0,1,0],List.replicate 8 1,List.replicate 10 1,
    (List.range 15).map (fun i => UInt8.ofNat (i%4))]
  for (v,id) in data.zipIdx do
    for w in [2,4,8] do ZStoredStudy.test v id w
