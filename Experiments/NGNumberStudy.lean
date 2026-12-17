import RCompress.Core.Numbering
import RCompress.Algorithms.Checkpoint.Variable.SuccessRank

namespace Experiments.NGNumberStudy

open RCompress RCompress.LZ RCompress.LZ.Checkpoint RCompress.LZ.Checkpoint.Variable

def run : IO Unit := do
  IO.println "required,reach,cases,distinctLabels,observations,capacity"
  let p := Limits.mk 8 1 64
  let sources : List Bytes := (List.range 9).flatMap fun n =>
    (List.range 73).map (fun j => (List.range n).map (fun i => (19*j+37*i+n*j).toUInt8))
  for s in [0,1,2,3,4,7,8] do
    let ts := if s == 0 then [] else [Token.copy s 2]
    for r in [0:9] do
      let mut labels : Std.HashSet Nat := {}
      let mut observed : Std.HashSet (Bytes × Bytes) := {}
      let mut valid := 0
      for h in sources do
        if let some z := observe p r h ts then
          let i := Variable.label r ts h
          unless i < Variable.capacity r ts do throw <| IO.userError "label range"
          labels := labels.insert i
          observed := observed.insert z
          valid := valid+1
      unless labels.size == observed.size do throw <| IO.userError "quotient size"
      IO.println s!"{s},{r},{valid},{labels.size},{observed.size},{Variable.capacity r ts}"

end Experiments.NGNumberStudy
