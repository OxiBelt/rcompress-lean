import RCompress.Algorithms.Checkpoint.Variable.RankWitness

namespace Experiments.NGCenterStudy

open RCompress RCompress.LZ RCompress.LZ.Checkpoint RCompress.LZ.Checkpoint.Variable

def run : IO Unit := do
  IO.println "seed,grant,reach,states,checked,successWitnesses,invalidWitnesses,limitWitnesses"
  let p := Limits.mk 16 1 8
  for s in [0,1,2,3,4,8,16,17] do
    let ts := if s == 0 then [Token.lit 42] else [Token.copy s 1,Token.copy 1 3]
    for k in [0,1,2,3,4,5] do
      for r in [0,1,3,4,5,7,16] do
        let cap := total p r k ts
        let trials := min 259 cap
        let mut ok := 0
        let mut bad := 0
        let mut limit := 0
        for j in [0:trials] do
          let i := j*(cap-1)/(trials-1)
          let h := exampleSource p r k ts i
          unless rank p r k ts h == i do throw <| IO.userError "state representative"
          match Checkpoint.stream p r h k ts with
          | .ok _ => ok := ok+1
          | .error .invalid => bad := bad+1
          | .error .outputLimit => limit := limit+1
        IO.println s!"{s},{k},{r},{cap},{trials},{ok},{bad},{limit}"

end Experiments.NGCenterStudy
