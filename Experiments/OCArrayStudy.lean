import RCompress.Algorithms.Reservation.CompactLoad

namespace Experiments.OCArrayStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation RCompress.LZ.Reservation.Compact

def run : IO Unit := do
  IO.println "capacity,n,positions,fullPuts,compactPuts,skipped,physical,continuations"
  for w in [0,1,3,7,256,1008,32768,65520] do
    for k in [0,1,w-1,w,w+1,3*w+7,131072] do
      let xs := (Array.range k).map fun i => UInt8.ofNat (19*i+i/17+1)
      let mut valid := 0
      let mut continued := 0
      for i in [0,w/2,w-1,w+7] do
        let s : Ring := ⟨Array.replicate w 201,i,w/2⟩
        let fast := Compact.load s xs
        let ref := xs.foldl Ring.put s
        unless fast == ref do throw <| IO.userError "physical"
        valid := valid+1
        let after := #[14,15,16,17,18]
        unless Compact.load fast after == after.foldl Ring.put ref do
          throw <| IO.userError "continuation"
        continued := continued+1
      IO.println s!"{w},{k},4,{k},{min k w},{k-w},{valid},{continued}"

end Experiments.OCArrayStudy
