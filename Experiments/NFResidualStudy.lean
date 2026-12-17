import RCompress.Algorithms.Checkpoint.ResidualCut

namespace Experiments.NFResidualStudy

open RCompress RCompress.LZ RCompress.LZ.Checkpoint

def run : IO Unit := do
  IO.println "reach,pairs,sameOutput,sameBoundary,missedByOutputOnly"
  let p := Limits.mk 8 1 32
  let histories : List Bytes := [[],[0],[1],[1,0],[0,0],[1,2,3],[4,2,3],[5,1,2,3],[9,4,2,3]]
  let tokens := [Token.lit 0,Token.copy 1 1,Token.copy 2 2,Token.copy 3 1,Token.copy 4 5]
  for r in [0,1,2,3,4,5,6,7,8] do
    let mut eligible := 0
    let mut same := 0
    let mut equal := 0
    for h in histories do
      for g in histories do
        for ts in [[]] ++ tokens.map (fun t => [t]) ++ tokens.flatMap (fun t => tokens.map (fun u => [t,u])) do
          if let some x := decode p h ts then
            eligible := eligible+1
            let matchNow := decode p g ts == some x
            let need := residual r ts
            let together := observe p r h ts == observe p r g ts
            unless together == (matchNow && retain need h == retain need g) do
              throw <| IO.userError "residual"
            if matchNow then same := same+1
            if together then equal := equal+1
    IO.println s!"{r},{eligible},{same},{equal},{same-equal}"

end Experiments.NFResidualStudy
