import RCompress.Formats.Zstd.Joint.KeySelect

open RCompress Zstd.Joined.Stored.Compact.Layout Octets

def main : IO Unit := do
  IO.println "rows,order,queries,candidates,correct_hits,partial_extra"
  let orders : List (List Plane) :=
    [Plane.all,Plane.all.reverse,[.d,.a,.e,.b,.c],[.b,.b,.c,.d,.e,.a]]
  for n in [0,2,8,17,63] do
    let xs := ((List.range n).map fun i =>
      BitVec.ofNat 40 (i%4 + 4294967296*(i/4))).toArray
    let t := columns xs
    let ids := List.range (n+2) ++ [0,1]
    for (ps,k) in orders.zipIdx do
      let mut correct := 0
      let mut extra := 0
      for m in [:n+3] do
        let query := BitVec.ofNat 40 (m%4 + 4294967296*(m/4))
        let q := Octets.split query
        let expected := ids.filter fun i => xs[i]? == some query
        let out := Plane.select t q ps ids
        unless out == expected do throw <| IO.userError "selection"
        let partialRow := Plane.select t q [.a,.b,.c,.d] ids
        correct := correct+out.length
        extra := extra+(partialRow.length-out.length)
      IO.println s!"{n},{k},{n+3},{ids.length},{correct},{extra}"
