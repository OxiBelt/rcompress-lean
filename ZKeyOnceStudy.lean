import RCompress.Formats.Zstd.Joint.KeyNormalize

open RCompress Zstd.Joined.Stored.Compact.Layout Octets Plane

def main : IO Unit := do
  IO.println "repeats,orders,checks,old_bytes,new_bytes,old_batches,new_batches"
  let x := ((List.range 45).map fun i => BitVec.ofNat 40 ((i%5)*256^3+i/4)).toArray
  let t := columns x
  let ids := List.range x.size
  for n in [0,1,2,8] do
    let mut old := 0
    let mut small := 0
    let mut work := 0
    let mut new := 0
    let mut checks := 0
    for ps in Plane.menu do
      let repeated := ps.flatMap (List.replicate (n+1))
      let cleaned := firsts Plane.all repeated
      unless cleaned == ps do throw <| IO.userError "normalization"
      for i in [:6] do
        let q := Octets.split (BitVec.ofNat 40 i)
        let earlier := levels t q repeated ids
        let later := levels t q cleaned ids
        unless Plane.select t q repeated ids == Plane.select t q cleaned ids &&
            earlier.sum ≥ later.sum && batches 8 earlier ≥ batches 8 later do
          throw <| IO.userError "trace"
        checks := checks+1
        old := old+earlier.sum
        small := small+later.sum
        work := work+batches 8 earlier
        new := new+batches 8 later
    IO.println s!"{n},{Plane.menu.length},{checks},{old},{small},{work},{new}"
