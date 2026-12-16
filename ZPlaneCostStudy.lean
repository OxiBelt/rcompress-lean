import RCompress.Formats.Zstd.Joint.KeyEffort

open RCompress Zstd.Joined.Stored.Compact.Layout Octets Plane

def main : IO Unit := do
  IO.println "case,order,width,rows,hits,word_bytes,touches,batches,idle_lanes"
  let shape := [(List.range 257).map (fun i => i),(List.range 257).map (fun i => i*256^3),
    (List.range 257).map (fun i => 17*(i%4))]
  for (vs,id) in shape.zipIdx do
    let x := (vs.map fun v => BitVec.ofNat 40 v).toArray
    let t := columns x
    let ids := List.range x.size
    let q := Octets.split 0
    for (ps,k) in [Plane.all,Plane.all.reverse].zipIdx do
      let stages := levels t q ps ids
      let hits := (Plane.select t q ps ids).length
      let n := scalarCost t q ps ids
      for w in [1,4,8,16,32] do
        let b := batches w stages
        unless n == stages.sum && 5*hits ≤ n && n ≤ 5*x.size &&
            n ≤ b*w && b*w ≤ n+5*(w-1) do throw <| IO.userError "pricing"
        IO.println s!"{id},{k},{w},{x.size},{hits},{5*x.size},{n},{b},{b*w-n}"
