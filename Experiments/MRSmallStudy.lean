import RCompress.Formats.Brotli.Snapshots.Order.WordMasks

namespace Experiments.MRSmallStudy

open RCompress RCompress.Brotli RCompress.Brotli.Snapshots
open RCompress.Brotli.Snapshots.OrderDP

open RCompress.Brotli.Snapshots.OrderDP.Pages

open RCompress.Brotli.Snapshots.OrderDP.Pages.Tail

open RCompress.Brotli.Snapshots.OrderDP.Pages.Tail.Prune

open RCompress.Brotli.Snapshots.OrderDP.Pages.Tail.Prune.Ranges

def run : IO Unit := do
  IO.println "positions,labels,periods,queries,slots,payload,stages,peak"
  for n in [0,1,7,8,9,16,512,2048,32767,32768] do
    for k in [1,7,8,9,15,16] do
      let xs := (List.range n).map fun i => i%k
      let mut b := Ranges.seedRow xs
      let mut peak := 0
      let mut stages := 0
      let mut total := 0
      let endU := (n-1)/8
      for u in [1:endU+1] do
        for i in [:Page.amount (8*u) n] do
          let got := Ranges.get b u i
          let start := 8*u*i
          let expected := key ((List.range (min k (min (8*u) (n-start)))).map fun j => (start+j)%k)
          unless got == expected do throw <| IO.userError "finite mask"
          peak := max peak got
          total := total+1
        if u < endU then
          let old := b.width
          b := Ranges.update b u
          if old != b.width then stages := stages+1
      unless b.masks.size == (n+7)/8 && b.masks.size*2 ≤ 8192 do throw <| IO.userError "sizes"
      IO.println s!"{n},{k},{endU},{total},{b.masks.size},{2*b.masks.size},{stages},{peak}"

end Experiments.MRSmallStudy
