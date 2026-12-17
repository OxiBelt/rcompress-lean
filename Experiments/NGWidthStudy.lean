import RCompress.Algorithms.Checkpoint.Variable.SuccessWidth

namespace Experiments.NGWidthStudy

open RCompress RCompress.LZ RCompress.LZ.Checkpoint RCompress.LZ.Checkpoint.Variable

def run : IO Unit := do
  IO.println "window,seed,reach,cut,knownFullBits,variableBits,overhead"
  for w in [1,2,4,8,16,32,64,128,256] do
    for s in ([0,1,w/4,w/2,w-1,w] : List Nat).eraseDups do
      let ts := if s == 0 then [] else [Token.copy s 1]
      for r in ([0,1,s,s+1,s+2,w/2,w-1,w] : List Nat).eraseDups do
        if r ≤ w then
          let cut := residual r ts
          let known := Checkpoint.bits w r ts
          let variableBits := bitCount r ts
          let cap := Variable.capacity r ts
          unless variableBits ≤ 8*w+1 && cap ≤ 2^variableBits &&
              (variableBits == 0 || 2^(variableBits-1) < cap) do
            throw <| IO.userError "exact width"
          unless variableBits == known+(if s < cut then 1 else 0) do
            throw <| IO.userError "length overhead"
          IO.println s!"{w},{s},{r},{cut},{known},{variableBits},{variableBits-known}"

end Experiments.NGWidthStudy
