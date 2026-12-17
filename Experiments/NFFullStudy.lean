import RCompress.Algorithms.Checkpoint.CheckpointReplay

namespace Experiments.NFFullStudy

open RCompress RCompress.LZ RCompress.LZ.Checkpoint

def run : IO Unit := do
  IO.println "window,reach,paths,accepted,invalid,outputLimit"
  for w in [0,1,2,3,8,16,256] do
    let p := Limits.mk w 3 258
    for r in ([0,1,2,3,7,w/2,w,w+1,32768] : List Nat).eraseDups do
      let mut yes := 0
      let mut bad := 0
      let mut lim := 0
      for n in [0,1,3,5,8,16,257] do
        let a := (List.range n).toArray.map (fun i => (43*i+9).toUInt8)
        for t in [Token.lit 66,Token.copy 0 3,Token.copy 2 1,Token.copy 3 3,
            Token.copy 8 9,Token.copy 16 3,Token.copy 257 3] do
          for k in [0,1,2,3,4,7,8,16,32] do
            let groups := [[],[t],[],[Token.lit 42,Token.copy 2 3],[]]
            let spec := Checkpoint.stream p r a.toList k groups.flatten
            for e in [Tape.serialEngine,Tape.splitEngine,Tape.vectorEngine 5] do
              match Checkpoint.replay e p r a k groups,spec with
              | .ok x,.ok y =>
                unless x == y do throw <| IO.userError "replay result"
                yes := yes+1
              | .error .invalid,.error .invalid => bad := bad+1
              | .error .outputLimit,.error .outputLimit => lim := lim+1
              | _,_ => throw <| IO.userError "replay error"
      IO.println s!"{w},{r},{yes+bad+lim},{yes},{bad},{lim}"

end Experiments.NFFullStudy
