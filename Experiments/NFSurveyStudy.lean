import RCompress.Algorithms.Checkpoint.FaultSurvey

namespace Experiments.NFSurveyStudy

open RCompress RCompress.LZ RCompress.LZ.Checkpoint

def run : IO Unit := do
  IO.println "window,credit,cases,accepted,invalid,limited"
  let choices := [Token.lit 88,Token.copy 0 7,Token.copy 1 0,Token.copy 1 2,Token.copy 1 3,
    Token.copy 2 4,Token.copy 3 5,Token.copy 4 6,Token.copy 5 7,Token.copy 8 8]
  for w in [0,1,3,4,8] do
    let p := Limits.mk w 3 7
    for k in [0,1,2,3,4,5,7,8,10,16,32] do
      let mut ok := 0
      let mut bad := 0
      let mut limit := 0
      for n in [0,1,2,5,10] do
        let h := (List.range n).map (fun i => (19*i+3).toUInt8)
        for t in choices do
          for u in choices do
            for v in choices do
              let ts := [t,u,v]
              match survey p n k ts,feed p (start p h k) ts with
              | .ok s,.ok (x,last) =>
                unless s == Credit.bill ts && s.size == x.length && last.left+x.length == k do
                  throw <| IO.userError "survey span"
                ok := ok+1
              | .error .invalid,.error .invalid => bad := bad+1
              | .error .outputLimit,.error .outputLimit => limit := limit+1
              | _,_ => throw <| IO.userError "survey priority"
      IO.println s!"{w},{k},{ok+bad+limit},{ok},{bad},{limit}"

end Experiments.NFSurveyStudy
