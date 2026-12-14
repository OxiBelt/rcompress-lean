import RCompress.Cost.DirectoryVolume
import RCompress.Experiments.DirectoryInputs

open RCompress Container Container.Access

def main : IO Unit := do
  IO.println "profile,case,available,entries,encoded,declared,first,last_end"
  for mode in [Convention.main,.ordering] do
    let p := Profile.mk mode false
    let key := if mode == .main then "main" else "ordering"
    for (name,xs) in Examples.inputs p do
      let a := xs.toArray
      let some f := inspect p xs | throw <| IO.userError "layout"
      let some head := listing mode true a | throw <| IO.userError "rows"
      unless listing mode false a == some head do throw <| IO.userError "promised"
      let some rs := head | do
        unless (listed f.entries).isNone do throw <| IO.userError "unavailable"
        IO.println s!"{key},{name},false,0,0,0,0,0"
        continue
      let delivered := rs.map (fun r => (r.header,r.payload a))
      let billed := volume rs
      let used := (rs.map Row.count).sum
      unless rs == f.entries.filterMap actual && delivered == f.entries.filterMap content &&
          billed == declared f.entries && used ≤ xs.length do
        throw <| IO.userError "projection"
      let mut prev := 0
      for r in rs do
        unless prev ≤ r.offset && r.offset < r.start && r.start+r.count ≤ a.size do
          throw <| IO.userError "order"
        prev := r.start+r.count
      let first := (rs.head?.map Row.start).getD 0
      IO.println s!"{key},{name},true,{rs.length},{used},{billed},{first},{prev}"
