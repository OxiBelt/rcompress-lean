import RCompress.Formats.Zstd.Joint.ParallelAddress

open RCompress Zstd.Joined.Stored.Compact.Layout

def main : IO Unit := do
  IO.println "width,plan,rounds,largest,comparisons,capacity,addresses,misses"
  let plans := [[35],[36],[5,5],[5,6],[6,5],[7,7],[3,3,2],
    [2,2,2,1],[1,1,1,1,2],[1,1,1,1,1,1]]
  for w in [128,133,134] do
    let a := table w
    for (ws,id) in plans.zipIdx do
      let mut checks := 0
      let mut wrong := 0
      for g in [:groups w] do
        let lo := start w g
        let hi := start w (g+1)
        for z in [lo,(lo+hi)/2,hi-1] do
          let p := probe a z
          let fast := SIMD.run p 0 ws
          let baseline := seek p 0 6
          let rows := SIMD.trace p 0 ws
          unless baseline == g && rows.map List.length == ws do
            throw <| IO.userError "trace"
          if fast != baseline then wrong := wrong+1
          checks := checks+1
      let cover := SIMD.capacity ws
      unless (wrong == 0) == decide (groups w ≤ cover) do throw <| IO.userError "coverage"
      IO.println s!"{w},{id},{ws.length},{ws.max?.getD 0},{ws.sum},{cover},{checks},{wrong}"
