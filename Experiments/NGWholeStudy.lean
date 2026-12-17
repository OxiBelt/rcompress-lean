import RCompress.Algorithms.Checkpoint.Variable.AllResponses

namespace Experiments.NGWholeStudy

open RCompress RCompress.LZ RCompress.LZ.Checkpoint RCompress.LZ.Checkpoint.Variable

def run : IO Unit := do
  IO.println "window,grant,trials,successes,invalid,limited,tagged,bodyBytes"
  for w in [0,1,2,4,8,64,256] do
    let p := Limits.mk w 3 258
    for k in [0,1,2,3,4,7,8,12,32] do
      let mut ok := 0
      let mut bad := 0
      let mut limit := 0
      let mut tags := 0
      let mut bytes := 0
      for n in [0,1,2,4,7,w,w+1] do
        let h := (List.range n).map (fun i => (3*i+4*n).toUInt8)
        for d in [0,1,2,3,4,8,16,w,w+1] do
          let ts := if d == 0 then [Token.lit 65] else [Token.copy d 3,Token.copy 3 4]
          for r in [0,1,2,3,4,w/2,w,w+7] do
            let z := save p r k ts h
            if z.tagged then tags := tags+1
            bytes := bytes+z.body.length
            match deliver p r k ts z,Checkpoint.stream p r h k ts with
            | .ok a,.ok b =>
              unless a == b do throw <| IO.userError "packet contents"
              ok := ok+1
            | .error .invalid,.error .invalid => bad := bad+1
            | .error .outputLimit,.error .outputLimit => limit := limit+1
            | _,_ => throw <| IO.userError "packet status"
      IO.println s!"{w},{k},{ok+bad+limit},{ok},{bad},{limit},{tags},{bytes}"

end Experiments.NGWholeStudy
