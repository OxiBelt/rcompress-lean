import RCompress.Formats.Zstd.Reverse.DeferredPosition

open RCompress LZ Zstd Backward Backward.Deferred

def sample (k : Nat) (i : Nat) : List Token :=
  (List.range k).map fun n =>
    let d := 1+(i*i+n*i+13*n*n)%257
    if (d+i)%4 == 0 then Token.lit 7 else .copy d (3+d%32)

def main : IO Unit := do
  IO.println "n,uniform,trials,empty,single,double,triple,raw_fees,new_fees"
  for n in [0,1,2,3,4,5,8,16,32,64] do
    for u in [true,false] do
      let mut counts : Array Nat := #[0,0,0,0]
      let mut raw := 0
      let mut new := 0
      for i in [:73] do
        let ts := sample n i
        let block := n*40
        let old := (Joined.Stored.Compact.tariff u block).record ts
        let x := (engine u block initial).record ts
        let k := x.state.openFees.length
        unless k ≤ 3 && x.state.base == old.state && x.state.openFees == Deferred.pending ts &&
            x.state.base.late.done == x.state.openFees.isEmpty do throw <| IO.userError "state"
        counts := counts.modify k (·+1)
        raw := raw + old.bits
        new := new + x.bits
      let values := String.intercalate "," (counts.toList.map toString)
      IO.println s!"{n},{u},73,{values},{raw},{new}"
