import RCompress.Formats.Brotli.Snapshots.Order.AnchorCriteria

namespace Experiments.MPAnchorsStudy

open RCompress RCompress.Brotli RCompress.Brotli.Snapshots
open RCompress.Brotli.Snapshots.OrderDP

open RCompress.Brotli.Snapshots.OrderDP.Pages

open RCompress.Brotli.Snapshots.OrderDP.Pages.Tail

def run : IO Unit := do
  IO.println "width,priorLimit,points,orderedPairs,leftFailures,rightFailures,leftBase4,rightBase4"
  for w in [:7] do
    for limit in [0,1,4,32] do
      let ps := (List.range (limit+1)).flatMap fun i => (List.range (w+1)).map (Point.mk i)
      let mut l := 0
      let mut r := 0
      let mut weakL := 0
      let mut weakR := 0
      for a in ps do
        for b in ps do
          let small := a.total < b.total || (a.total == b.total && a.prior ≤ b.prior)
          let short := a.prior < b.prior || (a.prior == b.prior && a.last ≤ b.last)
          if decide (a.leftCost ≤ b.leftCost) != small then l := l+1
          if decide (a.rightCost ≤ b.rightCost) != short then r := r+1
          if decide (4*a.prior+3*a.last ≤ 4*b.prior+3*b.last) != small then weakL := weakL+1
          if decide (4*a.prior+a.last ≤ 4*b.prior+b.last) != short then weakR := weakR+1
      if w ≤ 4 && (l+r != 0) then throw <| IO.userError "weights"
      IO.println s!"{w},{limit},{ps.length},{ps.length^2},{l},{r},{weakL},{weakR}"

end Experiments.MPAnchorsStudy
