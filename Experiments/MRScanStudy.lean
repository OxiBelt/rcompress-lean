import RCompress.Formats.Brotli.Snapshots.Order.ResidentDouble

namespace Experiments.MRScanStudy

open RCompress RCompress.Brotli RCompress.Brotli.Snapshots
open RCompress.Brotli.Snapshots.OrderDP

open RCompress.Brotli.Snapshots.OrderDP.Pages

open RCompress.Brotli.Snapshots.OrderDP.Pages.Tail

open RCompress.Brotli.Snapshots.OrderDP.Pages.Tail.Prune

open RCompress.Brotli.Snapshots.OrderDP.Pages.Tail.Prune.Ranges

def run : IO Unit := do
  IO.println "slots,width,reads,intermediateReads,reverseMisses"
  for n in [0,1,2,3,4,7,15,16,31,47,64] do
    let a := Array.ofFn fun j : Fin n => (2:Nat)^(j.val%16)
    for w in [0,1,2,3,4,7,8,16,31,64,128] do
      let ref := Ranges.parallel Zeta.natural a w
      let x := Ranges.resident Zeta.natural a w
      unless x == ref do throw <| IO.userError "resident"
      let wrong := (List.range n).reverse.foldl (fun b j =>
        b.setIfInBounds j (Ranges.combined Zeta.natural b w j)) a
      let bad := (List.range n).countP fun j => wrong[j]? != x[j]?
      for j in [:n+1] do
        let z := Ranges.sweep Zeta.natural a w j
        for k in [:n] do
          unless z[k]? == (if k < j then ref[k]? else a[k]?) do throw <| IO.userError "sweep"
      if n == 3 && w == 1 && bad != 1 then throw <| IO.userError "reverse witness"
      IO.println s!"{n},{w},{2*n},{(n+1)*n},{bad}"

end Experiments.MRScanStudy
