import RCompress.Algorithms.Checkpoint.AllFutures

namespace Experiments.NFFutureStudy

open RCompress RCompress.LZ RCompress.LZ.Checkpoint

def run : IO Unit := do
  IO.println "window,length,pairs,distinguishable,probes,absentSides"
  let sources : List Bytes := [[],[0],[1],[1,0],[1,1],[0,0],[1,2,3],[4,2,3],
    [5,1,2,3],[9,4,2,3],[0,1,2,3,4,5,6,7]]
  for w in [0,1,2,3,4,5,8,16,32] do
    for m in [1,2,3,7,16] do
      let p := Limits.mk w m m
      let mut pairs := 0
      let mut diff := 0
      let mut missing := 0
      for h in sources do
        for g in sources do
          pairs := pairs+1
          let mut equal := true
          for i in [0:w] do
            let a := Checkpoint.probe p h i m
            let b := Checkpoint.probe p g i m
            unless a == h.reverse[i]? && b == g.reverse[i]? do throw <| IO.userError "probe"
            if a.isNone != b.isNone then missing := missing+1
            if a != b then equal := false
          unless equal == (retain w h == retain w g) do throw <| IO.userError "prediction"
          if !equal then diff := diff+1
      IO.println s!"{w},{m},{pairs},{diff},{w*pairs},{missing}"

end Experiments.NFFutureStudy
