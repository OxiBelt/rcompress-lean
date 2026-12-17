import RCompress.Algorithms.Checkpoint.Variable.SurveyThreshold

namespace Experiments.NGAdmitStudy

open RCompress RCompress.LZ RCompress.LZ.Checkpoint RCompress.LZ.Checkpoint.Variable

def run : IO Unit := do
  IO.println "window,low,high,tests,admissions,invalid,limited"
  for w in [0,1,4,16,32] do
    for (lo,hi) in [(0,0),(1,1),(3,2),(3,8),(3,258)] do
      let p := Limits.mk w lo hi
      let mut accepted := 0
      let mut invalid := 0
      let mut limited := 0
      for d in [0,1,2,4,8,16,32] do
        for m in [0,1,2,3,4,8,9,258,259] do
          let ts := [Token.lit 33,Token.copy d m,Token.copy 2 3]
          for k in [0,1,3,8,12,32,512] do
            let state := decideAll p k ts
            for n in [0,1,2,4,16,33] do
              let h := List.replicate n (93 : UInt8)
              let f := state.reply n
              unless f == response (Checkpoint.stream p (w/2) h k ts) do
                throw <| IO.userError "classification"
              match f with
              | none => accepted := accepted+1
              | some .invalid => invalid := invalid+1
              | some .outputLimit => limited := limited+1
      IO.println s!"{w},{lo},{hi},{accepted+invalid+limited},{accepted},{invalid},{limited}"

end Experiments.NGAdmitStudy
