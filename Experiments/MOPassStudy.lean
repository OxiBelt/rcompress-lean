import RCompress.Formats.Brotli.Snapshots.Order.WidthTransform

namespace Experiments.MOPassStudy

open RCompress RCompress.Brotli RCompress.Brotli.Snapshots
open RCompress.Brotli.Snapshots.OrderDP

open RCompress.Brotli.Snapshots.OrderDP.Pages

open RCompress.Brotli.Snapshots.OrderDP.Pages.Zeta

def run : IO Unit := do
  IO.println "labels,pages,bit,cells,changed,maximum"
  for n in [:11] do
    let xs := (List.range 127).map fun i => (7*i*i+5*i+20)%2^n
    let mut a := natural.histogram n xs
    for k in [:n+1] do
      let b := natural.gather a k
      let mut changed := 0
      let mut peak := 0
      for m in [:2^n] do
        let h := natural.read b m
        unless h == Zeta.count xs (k+1) m do throw <| IO.userError "gather"
        if h != natural.read a m then
          unless m.testBit k do throw <| IO.userError "clear bit changed"
          changed := changed+1
        peak := max peak h
      IO.println s!"{n},{xs.length},{k},{b.size},{changed},{peak}"
      a := b

end Experiments.MOPassStudy
