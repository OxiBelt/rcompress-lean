import RCompress.Algorithms.Checkpoint.Variable.PossibleLengths

namespace Experiments.NGValidStudy

open RCompress RCompress.LZ RCompress.LZ.Checkpoint RCompress.LZ.Checkpoint.Variable

def run : IO Unit := do
  IO.println "window,credit,commands,funded,withShortRejection,maxRequired"
  for w in [1,2,4,8,16,32,64] do
    let p := Limits.mk w 3 258
    for k in [0,1,2,3,4,7,8,16,256,1024] do
      let mut tests := 0
      let mut passed := 0
      let mut short := 0
      let mut peak := 0
      for n in [0,1,2,3,8,16] do
        for d in [0,1,2,3,4,7,8,16,32,64] do
          for m in [1,3,4,16,258,259] do
            let ts := List.replicate n (Token.lit 17) ++ [Token.copy d m]
            tests := tests+1
            match decideAll p k ts with
            | .allow s =>
              passed := passed+1
              peak := max peak s
              unless s == (Credit.bill ts).seed && s == d-n && (Credit.bill ts).size ≤ k do
                throw <| IO.userError "threshold"
              if 0 < s then short := short+1
            | _ =>
              if 0 < d && d ≤ w && 3 ≤ m && m ≤ 258 && n+m ≤ k then
                throw <| IO.userError "lost parse"
      IO.println s!"{w},{k},{tests},{passed},{short},{peak}"

end Experiments.NGValidStudy
