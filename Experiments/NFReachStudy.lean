import RCompress.Algorithms.Checkpoint.ReachCeiling

namespace Experiments.NFReachStudy

open RCompress RCompress.LZ RCompress.LZ.Checkpoint

def run : IO Unit := do
  IO.println "window,distance,plans,priorScans,tightScans,insertions,wins"
  for w in [16,64,256,4096,32768] do
    for d in [1,2,4,8,16,w/2,w-1,w] do
      let mut scans := 0
      let mut tight := 0
      let mut mass := 0
      let mut wins := 0
      let mut count := 0
      for m in [1,3,8,16,64] do
        for n in [1,2,8,64,257] do
          let ts := List.replicate n (Token.copy d m)
          let reach := (Credit.bill ts).reach
          for r in [0,w/2,w] do
            let k := live w r ts
            let a := Credit.effort w ts k
            let b := Credit.effort reach ts k
            unless remote reach ts k == remote w ts k && b.1 ≤ min a.1 (reach-k) &&
                a.2 == b.2 do throw <| IO.userError "tighter scans"
            count := count+1
            scans := scans+a.1
            tight := tight+b.1
            mass := mass+b.2
            if b.1 < a.1 then wins := wins+1
      IO.println s!"{w},{d},{count},{scans},{tight},{mass},{wins}"

end Experiments.NFReachStudy
