import RCompress.Algorithms.Checkpoint.StreamOutcome

namespace Experiments.NFObservationStudy

open RCompress RCompress.LZ RCompress.LZ.Checkpoint

def run : IO Unit := do
  IO.println "window,grant,successfulStarts,comparisons,equalStreams"
  let histories : List Bytes := [[],[0],[1],[1,0],[3,1,0],[3,0,1],[1,3,1,0]]
  let blocks := [[],[Token.lit 55],[Token.copy 1 3],[Token.copy 2 7],
    [Token.lit 77,Token.copy 1 3],[Token.copy 3 4,Token.copy 4 3]]
  for w in [0,1,2,3,4,8] do
    let p := Limits.mk w 3 258
    for k in [0,1,3,4,6,7,16] do
      let mut starts := 0
      let mut same := 0
      for h in histories do
        for ts in blocks do
          for r in [0:w+1] do
            if let .ok (x,state) := Checkpoint.stream p r h k ts then
              unless state.history == retain r (h++x) && state.left+x.length == k do
                throw <| IO.userError "credit"
              starts := starts+1
              for g in histories do
                let matched := (Checkpoint.stream p r g k ts).toOption == some (x,state)
                unless matched == (observe p r h ts == observe p r g ts) do
                  throw <| IO.userError "observation"
                if matched then same := same+1
      IO.println s!"{w},{k},{starts},{starts*histories.length},{same}"

end Experiments.NFObservationStudy
