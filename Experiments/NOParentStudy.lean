import RCompress.Algorithms.Reservation.MinimumOrigin

namespace Experiments.NOParentStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Inverse

def run : IO Unit := do
  IO.println "denominator,profiles,targets,edges,liveOnly,peakOnly,tied"
  for d in [1,2,3,4,8,16] do
    let mut cases := 0
    let mut edges := 0
    let mut live := 0
    let mut peak := 0
    let mut ties := 0
    for h in [1,d,d+1,2*d,3*d,8*d] do
      for b in [d+1,2*d,2*d+1,3*d,4*d,10*d] do
        for y in [0:128] do
          let j := Inverse.parent h b d y
          let first := (y*d-1)/h
          let second := (y*d-d-1)/(b-d)
          if first < second then peak := peak+1
          else if first == second then ties := ties+1
          else live := live+1
          for x in (List.range 64) ++ [j-1,j,j+1] do
            unless decide (j ≤ x) == decide (Fits h b d x y) do throw <| IO.userError "bound"
            edges := edges+1
          cases := cases+1
    IO.println s!"{d},36,{cases},{edges},{live},{peak},{ties}"

end Experiments.NOParentStudy
