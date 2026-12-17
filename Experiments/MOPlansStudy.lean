import RCompress.Formats.Brotli.Snapshots.Order.CoverageTrade

namespace Experiments.MOPlansStudy

open RCompress RCompress.Brotli RCompress.Brotli.Snapshots
open RCompress.Brotli.Snapshots.OrderDP

open RCompress.Brotli.Snapshots.OrderDP.Pages

open RCompress.Brotli.Snapshots.OrderDP.Pages.Zeta

def run : IO Unit := do
  IO.println "labels,reuses,profile,active,fixed,perScan,perScatter,firstStrict,checked"
  let rates : List (String × Rates) := [
    ("unit",Zeta.units),("merge4",⟨1,1,2,1,4,1⟩),("scan4",⟨4,1,4,1,4,1⟩),
    ("noMaskCharge",⟨0,1,1,1,1,1⟩),("addOnly",⟨1,0,0,0,1,0⟩)]
  for n in [:17] do
    for t in [0,1,2,4,5,16] do
      for (name,r) in rates do
        let k := (r.first n t).getD 0
        let tests := [0,1,2,k-1,k,k+1,31,32,98,99,255,256,4096,65535,65536]
        for b in tests do
          let direct := b*t*lookups n*r.test
          let cost := b*r.bump + n*2^n*r.branch + (n*2^n/2)*r.merge + 2^n*r.clear + lookups n*t*r.fetch
          unless r.scan n t b == direct && r.grid n t b == cost &&
              decide (cost < direct) == (k > 0 && k ≤ b) do throw <| IO.userError "crossover"
        IO.println s!"{n},{t},{name},{lookups n},{r.fixed n t},{r.direct n t},{r.bump},{k},{tests.length}"

end Experiments.MOPlansStudy
