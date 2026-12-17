import RCompress.Algorithms.Checkpoint.GroupSurvey

namespace Experiments.NFGroupsStudy

open RCompress RCompress.LZ RCompress.LZ.Checkpoint

def run : IO Unit := do
  IO.println "window,source,splits,ok,invalid,outputLimit"
  for w in [0,1,2,4,8,16] do
    let p := Limits.mk w 3 258
    for n in [0,1,3,7,16] do
      let mut ok := 0
      let mut bad := 0
      let mut lim := 0
      for endToken in [Token.lit 0,Token.copy 0 1,Token.copy 3 3,Token.copy 4 258,Token.copy 17 4] do
        let ts := [Token.lit 1,Token.copy 2 3,Token.lit 5,Token.copy 8 3,endToken]
        for k in [0,1,4,5,8,9,12,266,267] do
          for i in [0:ts.length+1] do
            for j in [i:ts.length+1] do
              let groups := [[],ts.take i,[],(ts.drop i).take (j-i),ts.drop j,[]]
              match Checkpoint.inspect p n k Credit.empty groups,survey p n k ts with
              | .ok x,.ok y =>
                unless x == y do throw <| IO.userError "packet bill"
                ok := ok+1
              | .error .invalid,.error .invalid => bad := bad+1
              | .error .outputLimit,.error .outputLimit => lim := lim+1
              | _,_ => throw <| IO.userError "packet preflight"
      IO.println s!"{w},{n},{ok+bad+lim},{ok},{bad},{lim}"

end Experiments.NFGroupsStudy
