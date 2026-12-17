import RCompress.Algorithms.Checkpoint.Variable.CanonicalBase

namespace Experiments.NGNormalizeStudy

open RCompress RCompress.LZ RCompress.LZ.Checkpoint RCompress.LZ.Checkpoint.Variable

def run : IO Unit := do
  IO.println "window,reach,inputs,valid,removedBytes,unchangedLength"
  for w in [1,2,4,8,16,32,64] do
    let p := Limits.mk w 1 64
    for r in ([0,1,w/2,w-1,w,2*w] : List Nat).eraseDups do
      let mut total := 0
      let mut valid := 0
      let mut removed := 0
      let mut same := 0
      for n in [0:2*w+1] do
        let h := (List.range n).map (fun i => (i*17+n).toUInt8)
        for d in [0,1,2,4,8,16,32,64] do
          let ts := if d == 0 then [Token.lit 77] else [Token.copy d 3]
          total := total+1
          if (decode p h ts).isSome then
            let g := canonical r ts h
            unless observe p r h ts == observe p r g ts && g.length == Checkpoint.span n r ts do
              throw <| IO.userError "canonical"
            valid := valid+1
            removed := removed+(n-g.length)
            if g.length == n then same := same+1
      IO.println s!"{w},{r},{total},{valid},{removed},{same}"

end Experiments.NGNormalizeStudy
