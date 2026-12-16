import RCompress.Formats.Zstd.Reverse.PriceMachine

open RCompress LZ Zstd Backward Backward.Deferred

def source (ds : List Nat) (n : Nat) :=
  (List.range n).flatMap fun i =>
    let d := ds[i%ds.length]?.getD 1
    let lit := if i%4 == 2 then [Token.lit 0] else []
    lit ++ [Token.copy d (3+(i%39))]

def main : IO Unit := do
  IO.println "case,n,entering_histories,old_running,new_running,charge_drift,settled_sum"
  for (ds,id) in [[1,2,3,4],[5,6,4,1],[60,61,62,63],[508,509,510,511],[5,7,4,6]].zipIdx do
    for n in [0,1,2,3,4,15,32,64,128] do
      let ts := source ds n
      let size := 48*n
      let first := ((Deferred.engine false size initial).record ts).bits
      let next := ((Reduce.engine false size initial).record ts).bits
      let mut paid := 0
      let states := [initial,⟨61,61,61⟩,⟨508,509,510⟩,⟨6,4,5⟩]
      for r in states do
        let a := Deferred.engine false size r
        let b := Reduce.engine false size r
        unless a.cost ts == b.cost ts && a.cost ts == Deferred.bill false r ts do
          throw <| IO.userError "identity"
        paid := paid+a.cost ts
      IO.println s!"{id},{n},{states.length},{first},{next},{(next:Int)-first},{paid}"
