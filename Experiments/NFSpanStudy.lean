import RCompress.Algorithms.Checkpoint.ShortestBase

namespace Experiments.NFSpanStudy

open RCompress RCompress.LZ RCompress.LZ.Checkpoint

def run : IO Unit := do
  IO.println "source,reach,blocks,probes,strictGrowth,spanTotal,outputOnlyTotal"
  let p := Limits.mk 32 1 64
  for n in [0,1,2,4,8,16,32,47] do
    let h := (List.range n).map (fun i => (i*19+23).toUInt8)
    for r in [0,1,3,8,16,24,32] do
      let mut valid := 0
      let mut tried := 0
      let mut extra := 0
      let mut total := 0
      let mut seed := 0
      for d in [0,1,2,5,8,16,31,32,33] do
        for m in [0,1,2,7,16,33] do
          let ts := if d = 0 then List.replicate m (Token.lit 65) else [Token.copy d m]
          if (decode p h ts).isSome then
            let need := Checkpoint.span n r ts
            let original := observe p r h ts
            valid := valid+1
            total := total+need
            seed := seed+(Credit.bill ts).seed
            if (Credit.bill ts).seed < need then extra := extra+1
            for q in [0:n+2] do
              tried := tried+1
              unless (observe p r (retain q h) ts == original) == decide (need ≤ q) do
                throw <| IO.userError "minimal extent"
      IO.println s!"{n},{r},{valid},{tried},{extra},{total},{seed}"

end Experiments.NFSpanStudy
