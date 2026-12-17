import RCompress.Algorithms.Checkpoint.ScanBarrier

namespace Experiments.NFNoScanStudy

open RCompress RCompress.LZ RCompress.LZ.Checkpoint

def run : IO Unit := do
  IO.println "window,output,validResiduals,checks,inspectionWins,arbitraryOffsetWins"
  for w in [1,2,3,4,8,16,32,64,128] do
    for n in ([0,1,w/2,w-1,w,w+1,2*w] : List Nat).eraseDups do
      let ts := List.replicate n (Token.copy 1 1)
      let old := (Credit.effort w ts 0).1
      let mut wins := 0
      let mut other := 0
      for r in [0:w+1] do
        let k := live w r ts
        let shifted := (Credit.effort w ts k).1
        if shifted < old then wins := wins+1
        if (Credit.effort w ts r).1 < old then other := other+1
        unless old == shifted do throw <| IO.userError "no expiry"
      IO.println s!"{w},{n},{w-n+1},{w+1},{wins},{other}"

end Experiments.NFNoScanStudy
