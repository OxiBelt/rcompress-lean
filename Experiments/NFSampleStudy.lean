import RCompress.Algorithms.Checkpoint.CheckpointControls

namespace Experiments.NFSampleStudy

open RCompress RCompress.LZ RCompress.LZ.Checkpoint

def run : IO Unit := do
  IO.println "window,source,workload,reach,summaryKnown,method,payload,inspections,insertions,restoreWrites,efficient"
  for w in [16,256,4096,32768] do
    for n in [w/4,w] do
      let cases := [("text",List.replicate 31 (Token.lit 97)),
        ("run",List.replicate 4 (Token.copy 1 16)),
        ("sparse",[Token.copy n 3,Token.lit 77,Token.copy 2 3]),
        ("far",List.replicate 4 (Token.copy n 16)),
        ("tail",List.replicate 32 (Token.lit 1) ++ [Token.copy n 3]),
        ("local",List.replicate 7 (Token.lit 5) ++ List.replicate 12 (Token.copy 7 11))]
      for (label,ts) in cases do
        for r in ([0,min w 16,w/2,w] : List Nat).eraseDups do
          for known in [false,true] do
            let f := Checkpoint.cost w n r ts known
            let front := Checkpoint.frontier f
            unless !front.isEmpty && decide ((f .shifted).atMost (f .union)) do
              throw <| IO.userError "frontier"
            for m in methods do
              let c := f m
              let name := match m with
                | .window => "window"
                | .suffix => "suffix"
                | .union => "union"
                | .shifted => "shifted"
              IO.println s!"{w},{n},{label},{r},{known},{name},{c.payload},{c.inspections},{c.insertions},{c.restoreWrites},{front.contains m}"

end Experiments.NFSampleStudy
