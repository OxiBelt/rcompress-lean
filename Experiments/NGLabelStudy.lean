import RCompress.Algorithms.Checkpoint.Variable.TotalRank

namespace Experiments.NGLabelStudy

open RCompress RCompress.LZ RCompress.LZ.Checkpoint RCompress.LZ.Checkpoint.Variable

def run : IO Unit := do
  IO.println "distance,credit,reach,totalStates,sampled,comparisons,agreements"
  let p := Limits.mk 8 3 258
  let histories : List Bytes := (List.range 11).flatMap (fun n =>
    (List.range 5).map (fun j => (List.range n).map (fun i => (i+j*13).toUInt8)))
  let stamp := fun (z : Except Fault (Bytes × State)) => (response z,z.toOption)
  for d in [0,1,2,4,8,9] do
    let ts := [Token.copy d 3,Token.copy 1 4]
    for k in [0,2,3,4,6,7,8,16] do
      for r in [0,1,3,7,8,16] do
        let rows := histories.map fun h =>
          (rank p r k ts h,stamp (Checkpoint.stream p r h k ts))
        let cap := total p r k ts
        let mut equal := 0
        for (a,x) in rows do
          unless a < cap do throw <| IO.userError "code range"
          for (b,y) in rows do
            unless (a == b) == (x == y) do throw <| IO.userError "label equality"
            if a == b then equal := equal+1
        IO.println s!"{d},{k},{r},{cap},{histories.length},{rows.length^2},{equal}"

end Experiments.NGLabelStudy
