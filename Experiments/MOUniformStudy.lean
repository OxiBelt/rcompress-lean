import RCompress.Formats.Brotli.Snapshots.Order.ResidentCounts

namespace Experiments.MOUniformStudy

open RCompress RCompress.Brotli RCompress.Brotli.Snapshots
open RCompress.Brotli.Snapshots.OrderDP

open RCompress.Brotli.Snapshots.OrderDP.Pages

open RCompress.Brotli.Snapshots.OrderDP.Pages.Zeta

def run : IO Unit := do
  IO.println "labels,pages,rounds,tables,cellsChecked,peak,serialSlots,parallelSlots"
  for n in [0,1,2,3,4,5,6,7,8,10,12,15,16] do
    for b in [0,23,256] do
      let xs := (List.range b).map fun i => (i*991+i*i*i+5)%2^n
      let mut a := natural.histogram n xs
      let mut v := a
      let mut peak := 0
      for k in [:n] do
        a := natural.gather a k
        v := natural.resident v k
        unless a == v do throw <| IO.userError "different layers"
        peak := max peak (v.foldl max 0)
      unless v == natural.tabulate n xs && a == natural.gatherAll n xs do
        throw <| IO.userError "different endpoints"
      IO.println s!"{n},{b},{n},{n+1},{(n+1)*2^n},{max b peak},{2^n},{(if n == 0 then 1 else 2)*2^n}"

end Experiments.MOUniformStudy
