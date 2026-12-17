import RCompress.Algorithms.Checkpoint.CheckpointReplay
import RCompress.Algorithms.Checkpoint.Variable.LabelCensus

namespace Experiments.NGOracleStudy

open RCompress RCompress.LZ RCompress.LZ.Checkpoint RCompress.LZ.Checkpoint.Variable

def run : IO Unit := do
  IO.println "profile,credit,reach,histories,distinctResponses,predicted,bits,successes,invalid,limited"
  let p := Limits.mk 2 1 8
  for (name,ts,k,r) in [("reject",[Token.copy 3 1],1,0),("limit",[Token.copy 1 3],1,0),
      ("mixed",[Token.copy 2 1,Token.copy 1 3],1,0),("empty",[],0,0),
      ("short",[],0,1),("sparse",[Token.copy 2 1],1,0),("wide",[],0,2),
      ("tagged",[Token.copy 1 1],1,2),("literal",[Token.lit 11],1,2),
      ("two",[Token.copy 2 2],2,2),("old",[Token.copy 2 1],1,2)] do
    let mut cases := 0
    let mut hist : Std.HashSet (Nat × Bytes × Bytes × Nat) := {}
    let mut accepted := 0
    let mut bad := 0
    let mut lim := 0
    for n in [0:3] do
      for i in [0:256^n] do
        let h := match n with
          | 0 => []
          | 1 => [i.toUInt8]
          | _ => [(i/256).toUInt8,i.toUInt8]
        cases := cases+1
        match Checkpoint.stream p r h k ts with
        | .ok (out,state) =>
          hist := hist.insert (0,out,state.history,state.left)
          accepted := accepted+1
        | .error .invalid =>
          hist := hist.insert (1,[],[],0)
          bad := bad+1
        | .error .outputLimit =>
          hist := hist.insert (2,[],[],0)
          lim := lim+1
    let predicted := total p r k ts
    unless cases == 65793 && hist.size == predicted do throw <| IO.userError "census"
    IO.println s!"{name},{k},{r},{cases},{hist.size},{predicted},{allBits p r k ts},{accepted},{bad},{lim}"

end Experiments.NGOracleStudy
