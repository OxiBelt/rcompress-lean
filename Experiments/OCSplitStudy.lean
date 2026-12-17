import RCompress.Algorithms.Reservation.ErasedPrefix

namespace Experiments.OCSplitStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation RCompress.LZ.Reservation.Compact

def run : IO Unit := do
  IO.println "capacity,runs,elided,requestsSaved,malformed,blindMismatches"
  for w in [0,1,2,3,5,8,13,31,127,1008] do
    let mut runs := 0
    let mut short := 0
    let mut saved := 0
    let mut invalid := 0
    let mut blind := 0
    for i in [0,w/2,w-1,w,w+1] do
      for used in [0,w/2,w,w+5] do
        let s : Ring := ⟨Array.replicate w 217,i,used⟩
        for k in [0,1,w-1,w,w+1,w+7,2*w,5*w+11] do
          let xs := (List.range k).map fun j => UInt8.ofNat (31*j+17)
          let ref := s.load xs
          unless Compact.compact s xs == ref do throw <| IO.userError "full update"
          if w < k then short := short+1
          if i ≥ max 1 w || used > w then invalid := invalid+1
          if s.load (xs.drop (k-w)) != ref then blind := blind+1
          saved := saved+(k-w)
          runs := runs+1
    IO.println s!"{w},{runs},{short},{saved},{invalid},{blind}"

end Experiments.OCSplitStudy
