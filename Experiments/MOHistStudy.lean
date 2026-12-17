import RCompress.Formats.Brotli.Snapshots.Order.RequiredMasks

namespace Experiments.MOHistStudy

open RCompress RCompress.Brotli RCompress.Brotli.Snapshots
open RCompress.Brotli.Snapshots.OrderDP

open RCompress.Brotli.Snapshots.OrderDP.Pages

open RCompress.Brotli.Snapshots.OrderDP.Pages.Zeta

def run : IO Unit := do
  IO.println "labels,pages,invalid,slots,occupied,peak,represented"
  for n in [:13] do
    for b in [0,1,17,256,2049] do
      let xs := (List.range b).map fun i => ((i*i+31*i+1)%(2^n+1))
      let a := natural.histogram n xs
      let mut represented := 0
      let mut occupied := 0
      let mut peak := 0
      for m in [:2^n] do
        let v := a[m]?.getD 0
        unless v == xs.count m do throw <| IO.userError "frequency"
        represented := represented+v
        peak := max peak v
        if v > 0 then occupied := occupied+1
      let invalid := xs.count (2^n)
      unless a.size == 2^n && represented + invalid == b do throw <| IO.userError "range"
      IO.println s!"{n},{b},{invalid},{a.size},{occupied},{peak},{represented}"

end Experiments.MOHistStudy
