import RCompress.Formats.Zstd.Joint.PendingHybrid

open RCompress Zstd Zstd.Joined Pending Hybrid

namespace ZHybridStudy

def scenarios : List (Ledger × Ledger) :=
  [(regression,Guard.cheap 23),(Guard.large false 0,Guard.cheap 24),
    (machine.record first,machine.record second),
    (machine.record second,machine.record first),
    (Guard.cheap 0,Guard.cheap 0),(Guard.cheap 0,Guard.large true 7)]

end ZHybridStudy

def main : IO Unit := do
  IO.println "pair,prefix,direct,hybrid,settled,accept"
  for ((x,y),k) in ZHybridStudy.scenarios.zipIdx do
    for i in [0,1,16,71,72,73,74,128,4095,131071] do
      let raw := visits x y (List.range (i+1))
      let n := probes i x y
      let v := compute i x y
      unless v == Pending.test i x y && n ≤ min (i+1) 73 do
        throw <| IO.userError "hybrid"
      IO.println s!"{k},{i},{raw},{n},{(Guard.early x y).isSome},{v}"
