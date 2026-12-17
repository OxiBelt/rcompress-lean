import RCompress.Algorithms.Checkpoint.Variable.SuccessUnrank

namespace Experiments.NGDecodeStudy

open RCompress RCompress.LZ RCompress.LZ.Checkpoint RCompress.LZ.Checkpoint.Variable

def run : IO Unit := do
  IO.println "seed,reach,states,checked,minimumHistory,maximumHistory"
  let p := Limits.mk 8 1 16
  for s in [0,1,2,3,5,8] do
    let ts := if s == 0 then [Token.lit 1] else [Token.copy s 2]
    for r in [0,1,2,3,4,5,7,8] do
      let cap := Variable.capacity r ts
      let trials := min cap 1025
      let mut lo := 8
      let mut hi := 0
      for i in [0:trials] do
        let rank := i*(cap-1)/(trials-1)
        let h := Variable.source r ts rank
        unless (observe p r h ts).isSome && h == canonical r ts h &&
            Variable.label r ts h == rank do throw <| IO.userError "state representative"
        lo := min lo h.length
        hi := max hi h.length
      unless lo == s && hi == max s (residual r ts) do throw <| IO.userError "length promise"
      IO.println s!"{s},{r},{cap},{trials},{lo},{hi}"

end Experiments.NGDecodeStudy
