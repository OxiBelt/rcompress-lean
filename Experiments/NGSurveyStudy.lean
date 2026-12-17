import RCompress.Algorithms.Checkpoint.Variable.LengthThreshold

namespace Experiments.NGSurveyStudy

open RCompress RCompress.LZ RCompress.LZ.Checkpoint RCompress.LZ.Checkpoint.Variable

def run : IO Unit := do
  IO.println "window,limit,triples,observations,alwaysInvalid,alwaysLimit,splitFaults,canSucceed"
  let commands := [Token.lit 77,Token.copy 0 3,Token.copy 1 1,Token.copy 1 3,Token.copy 2 3,
    Token.copy 4 3,Token.copy 5 4,Token.copy 8 5,Token.copy 16 6,Token.copy 17 8]
  for w in [0,1,2,4,8,16] do
    let p := Limits.mk w 3 6
    for k in [0,1,2,3,4,5,7,8,9,11,15,18] do
      let mut invalid := 0
      let mut credit := 0
      let mut mixed := 0
      let mut success := 0
      for a in commands do
        for b in commands do
          for c in commands do
            let ts := [a,b,c]
            let q := decideAll p k ts
            match q with
            | .reject => invalid := invalid+1
            | .credit 0 => credit := credit+1
            | .credit _ => mixed := mixed+1
            | .allow _ => success := success+1
            for n in [0:w+2] do
              let h : Bytes := List.replicate n 33
              unless q.reply n == response (feed p (start p h k) ts) do
                throw <| IO.userError "threshold"
      let total := commands.length^3
      IO.println s!"{w},{k},{total},{total*(w+2)},{invalid},{credit},{mixed},{success}"

end Experiments.NGSurveyStudy
