import RCompress.Algorithms.Checkpoint.OffsetPlan

namespace Experiments.NFShiftStudy

open RCompress RCompress.LZ RCompress.LZ.Checkpoint

def run : IO Unit := do
  IO.println "window,displacement,plans,ordinaryInsertions,shiftedInsertions,remainingPositions"
  for w in [1,2,4,8,16,32,64,128,256] do
    for k in ([0,1,w/4,w/2,w-1,w,w+1] : List Nat).eraseDups do
      let mut ordinary := 0
      let mut shifted := 0
      let mut plans := 0
      let mut live := 0
      for d in ([1,2,3,4,7,8,16,31,w] : List Nat).eraseDups do
        if d ≤ w then
          for m in [1,2,3,7,16,64] do
            let ts := List.replicate (w/m+3) (Token.copy d m)
            let js := remote w ts k
            unless js == (Credit.indices ts).filter (k ≤ ·) do
              throw <| IO.userError "shifted address order"
            plans := plans+1
            ordinary := ordinary+(Credit.effort w ts 0).2
            shifted := shifted+(Credit.effort w ts k).2
            live := live+js.length
      IO.println s!"{w},{k},{plans},{ordinary},{shifted},{live}"

end Experiments.NFShiftStudy
