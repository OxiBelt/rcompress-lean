import RCompress.Algorithms.Checkpoint.CheckpointMinimum

namespace Experiments.NFOptimalStudy

open RCompress RCompress.LZ RCompress.LZ.Checkpoint

def run : IO Unit := do
  IO.println "block,reach,sources,outputs,observablePairs,capacity"
  let p := Limits.mk 2 1 8
  let cases : List (String × List Token) := [("empty",[]),("literal",[.lit 123]),
    ("oldest",[.copy 2 1]),("newest",[.copy 1 1])]
  for (name,ts) in cases do
    for r in [0,1,2] do
      let mut outputs : Std.HashSet Bytes := {}
      let mut pairs : Std.HashSet (Bytes × Bytes) := {}
      for i in [0:65536] do
        let h := [(i/256).toUInt8,i.toUInt8]
        let some pair := observe p r h ts | throw <| IO.userError "oracle parse"
        outputs := outputs.insert pair.1
        pairs := pairs.insert pair
      let cap := 2^Checkpoint.bits 2 r ts
      unless cap == pairs.size do throw <| IO.userError "state count"
      IO.println s!"{name},{r},65536,{outputs.size},{pairs.size},{cap}"

end Experiments.NFOptimalStudy
