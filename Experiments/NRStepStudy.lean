import RCompress.Algorithms.Reservation.ReverseSlice

namespace Experiments.NRStepStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Marks
open RCompress.LZ.Reservation.Marks.Wide

def run : IO Unit := do
  IO.println "pattern,checks,whole,partial,zeroResult,boundary"
  for (name,bits) in [("empty",#[]),("ones",Array.replicate 32 (UInt64.ofNat (2^64-1))),
      ("graded",(Array.range 32).map (fun i => UInt64.ofNat ((2^64-1)/(2*i+1))))] do
    let mut all := 0
    let mut whole := 0
    let mut empty := 0
    let mut clear := 0
    for x in [1:1025] do
      for span in [1,2,3,31,32,33,63,64,65,129,257,511] do
        let k := min span x
        let pass := Wide.begin bits x
        let next := peel bits x k pass
        unless next.left < k && next.low-next.left == x-k &&
            hits bits (x-k) k == hits bits (x-k) next.left + next.count &&
            next.latch.loads+next.low/64 == pass.loads+x/64 do throw <| IO.userError "slice"
        all := all+1
        if next.left == 0 then whole := whole+1
        if next.count == 0 then empty := empty+1
        if next.low%64 == 0 then clear := clear+1
    IO.println s!"{name},{all},{whole},{all-whole},{empty},{clear}"

end Experiments.NRStepStudy
