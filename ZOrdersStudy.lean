import RCompress.Formats.Zstd.Joint.KeyOrders

open RCompress Zstd.Joined.Stored.Compact.Layout Octets Plane

def main : IO Unit := do
  IO.println "index,keys,queries,permutations,distinct,matches,min_reads,max_reads"
  let cases : List (Array Word) :=
    [#[],#[0,0,0,0],#[0,1,256,65536,16777216,4294967296],
      ((List.range 32).map fun i => BitVec.ofNat 40 ((i%8)*16777216+i/4)).toArray]
  for (x,id) in cases.zipIdx do
    let t := columns x
    let ids := List.range x.size
    let inputs : List Word := [0,1,256,65536,16777216,4294967296,42]
    let mut hits := 0
    let mut work := []
    let unique := Plane.menu.eraseDups.length
    unless unique == 120 do throw <| IO.userError "orders"
    for ps in Plane.menu do
      let mut n := 0
      for q in inputs do
        let out := Plane.select t (Octets.split q) ps ids
        unless out == ids.filter (fun i => x[i]? == some q) do throw <| IO.userError "match"
        hits := hits+out.length
        n := n+(levels t (Octets.split q) ps ids).sum
      work := n::work
    IO.println s!"{id},{x.size},{inputs.length},{Plane.menu.length},{unique},{hits},{work.min?.getD 0},{work.max?.getD 0}"
