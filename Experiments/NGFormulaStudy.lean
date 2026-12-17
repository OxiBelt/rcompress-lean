import RCompress.Algorithms.Checkpoint.Variable.ExactWidth

namespace Experiments.NGFormulaStudy

open RCompress RCompress.LZ RCompress.LZ.Checkpoint RCompress.LZ.Checkpoint.Variable

def run : IO Unit := do
  IO.println "window,grant,case,reach,states,exactBits,unusedPatterns"
  for w in [1,2,4,8,16,32] do
    let p := Limits.mk w 1 64
    for k in [0,1,2,3,4,7,8,16] do
      for (label,ts) in [("none",[]),("literal",[Token.lit 11]),("one",[Token.copy 1 1]),
          ("sparse",[Token.copy w 1]),("mixed",[Token.copy 1 2,Token.copy w 3]),
          ("bad",[Token.copy 0 1])] do
        for r in ([0,1,w/2,w,w+1] : List Nat).eraseDups do
          let cap := total p r k ts
          let width := allBits p r k ts
          unless cap ≤ 2^width && (width == 0 || 2^(width-1) < cap) do
            throw <| IO.userError "width"
          IO.println s!"{w},{k},{label},{r},{cap},{width},{2^width-cap}"

end Experiments.NGFormulaStudy
