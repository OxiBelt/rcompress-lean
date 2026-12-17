import RCompress.Algorithms.Reservation.WordIntervals

namespace Experiments.NRLaneStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Marks
open RCompress.LZ.Reservation.Marks.Wide

def run : IO Unit := do
  IO.println "upper,intervals,empty,aligned,fragments,largest"
  for high in [0,1,2,31,63,64,65,126,127,128,129,191,192,193,257,512,4096] do
    let mut exact := 0
    let mut pieces := 0
    let mut longest := 0
    for n in [0:high+1] do
      let mut upper := high
      let mut left := n
      let mut seen := 0
      for _ in [0:n] do
        if left == 0 then break
        let size := Wide.width upper left
        unless 0 < size && size ≤ left && (upper-size)/64 == (upper-1)/64 do
          throw <| IO.userError "split"
        upper := upper-size
        left := left-size
        seen := seen+1
      unless upper == high-n && seen == Wide.blocks high n do throw <| IO.userError "extent"
      if upper%64 == 0 then exact := exact+1
      pieces := pieces+seen
      longest := max longest seen
    IO.println s!"{high},{high+1},1,{exact},{pieces},{longest}"

end Experiments.NRLaneStudy
