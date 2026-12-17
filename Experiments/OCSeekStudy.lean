import RCompress.Algorithms.Reservation.JumpedCursor

namespace Experiments.OCSeekStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation RCompress.LZ.Reservation.Compact

def run : IO Unit := do
  IO.println "capacity,checks,badPosition,wrapped,correct"
  for w in [0,1,2,3,5,7,16,31,127,1008,4096] do
    let mut tests := 0
    let mut bad := 0
    let mut wraps := 0
    for i in [0,1,w/2,w-1,w,w+7,2^62] do
      let s : Ring := ⟨Array.replicate w 24,i,w⟩
      for n in [1,2,max 1 (w-1),max 1 w,w+1,7*w+3] do
        let next := jump s n
        let naive := s.load (List.replicate n 255)
        unless next.cursor == naive.cursor && next.cells == s.cells && next.used == 0 do
          throw <| IO.userError "cursor"
        if i ≥ max w 1 then bad := bad+1
        if 0 < w && i < w && w ≤ i+n then wraps := wraps+1
        tests := tests+1
    IO.println s!"{w},{tests},{bad},{wraps},{tests}"

end Experiments.OCSeekStudy
