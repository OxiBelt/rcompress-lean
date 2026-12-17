import RCompress.Algorithms.Reservation.UniformSchedule
import RCompress.Algorithms.Reservation.DirectRoute

namespace Experiments.NXRouteStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Buffer
open RCompress.LZ.Reservation.Buffer.Batch

def run : IO Unit := do
  IO.println "w,startStates,checks,oversized,unchanged,unnecessaryGrowth,maxSkipped"
  for w in [0,1,2,3,7,8,31,32,127,257,1024,32768] do
    let mut checked := 0
    let mut over := 0
    let mut same := 0
    let mut saved := 0
    let mut peak := 0
    for n in [0,1,2,w/2,w-1,w,w+1,w+7] do
      let a := Buffer.start (Joint.schedule 2 3 1 w) (List.replicate n 73)
      for k in [0,1,2,3,4,w/2,w-1,w,w+1,w+13] do
        let t := (stage a).append (List.replicate k 19)
        let direct := destination a.control t
        let serial := (Buffer.commit a.control t).control
        unless direct == serial && min direct.bill.held t.available == min w (n+k) do
          throw <| IO.userError "controller"
        let skips := a.control.pending.length-direct.pending.length-1
        saved := saved+skips
        peak := max peak skips
        if a.control == direct then same := same+1
        if t.available > w then over := over+1
        checked := checked+1
    IO.println s!"{w},8,{checked},{over},{same},{saved},{peak}"

end Experiments.NXRouteStudy
