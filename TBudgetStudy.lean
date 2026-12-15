import RCompress.Formats.Container.TileBudget

open RCompress RCompress.Container Tiles Density

def main : IO Unit := do
  IO.println "budget,batch,maximum,plan,products,divisions,adds,wide_tests,cached_bytes,admitted,pareto"
  for w in [0,1,2,8,16,32,64,128,256,512,1024,65535,2^48,2^60,2^63,2^64-1] do
    let maxN := Density.last w
    let probe := [0,1,2,3,4,maxN-1,maxN,maxN+1,2^63-1,2^63]
    for n in probe do
      let got := Density.test (BitVec.ofNat 64 n) (BitVec.ofNat 64 w)
      let want := if n < 2^63 then some (decide (n ≤ maxN)) else none
      unless got == want do throw <| IO.userError "cutoff"
      if n ≤ 200000 then
        let a := (Row.power n).total
        let needed := if a == 1 then 0 else (a-1).log2+1
        unless (needed ≤ w) == (n ≤ maxN) do throw <| IO.userError "capacity"
    for m in [1,2,16,256] do
      let xs := (List.range m).map fun i => max 4 (min (2^63-1) (maxN+i%7-3))
      let wanted := xs.map fun n => decide (fast n ≤ w)
      for p in [Budget.Policy.direct,.rhs,.cutoff] do
        let out := Budget.admitted p w xs
        unless out == wanted do throw <| IO.userError "plan"
        let bill := Budget.bill p m
        let accepted := out.count true
        IO.println s!"{w},{m},{maxN},{repr p},{bill.multiplies},{bill.divides},{bill.additions},{bill.wideTests},{bill.saved},{accepted},{Budget.survives m p}"
