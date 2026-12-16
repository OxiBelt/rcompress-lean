import RCompress.Formats.Zstd.Joint.AddressOptimum

open RCompress Zstd.Joined.Stored.Compact.Layout.SIMD

def main : IO Unit := do
  IO.println "regions,limit,rounds,work,capacity,max_lanes,active_rounds"
  for n in [36,37] do
    for k in [1,2,3,4,5,6,7,8,16,36] do
      for d in [1:7] do
        let grid := Optimal.layer k 36 d
        let some m := (List.range 37).find? (fun m =>
          decide (n ≤ capacity (grid[m]?.getD []))) | continue
        let ws := grid[m]?.getD []
        let alg := tree 0 ws
        unless ws.sum == m && (List.range n).all (fun g => alg.run g == g &&
            run (yes g) 0 ws == g) do throw <| IO.userError "capacity"
        let h := (ws.filter (· != 0)).length
        IO.println s!"{n},{k},{d},{m},{capacity ws},{ws.max?.getD 0},{h}"
