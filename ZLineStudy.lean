import RCompress.Formats.Zstd.Joint.TrailingSweep

open RCompress Zstd.Joined.Stored Compact.Context Sweep

def main : IO Unit := do
  IO.println "limits,runs,checks,slot_pairs,visits,largest"
  for m in [0,1,2,5] do
    for n in [0,1,4,16,73] do
      let mut used := 0
      let mut maximum := 0
      for seed in [:10] do
        let points (a z : Nat) := (List.range z).map fun i =>
          Peak.mk ((i+a)/3) (Int.ofNat ((i*7+seed+a)%11)-6)
        let xs := points (if seed = 9 then 3*n+6 else seed) m
        let ys := points (9-seed) n
        for k in ([-13,-5,-1,0,1,5,12] : List Int) do
          let (ok,t) := Sweep.run k xs ys
          let naive := xs.all fun l => ys.all fun p =>
            decide (p.pos < l.pos → l.value+p.value ≤ k)
          unless ok == naive && t ≤ m+n do throw <| IO.userError "ordered"
          used := used+t
          maximum := max maximum t
      IO.println s!"{m},{n},70,{70*m*n},{used},{maximum}"
