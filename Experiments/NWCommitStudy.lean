import RCompress.Algorithms.Reservation.UniformSchedule
import RCompress.Algorithms.Reservation.ReserveRelease

namespace Experiments.NWCommitStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Buffer

def run : IO Unit := do
  IO.println "w,inputs,cuts,nonemptyFirst,nonemptyLast,capacityChanges,rollover"
  for w in [0,1,2,3,4,7,8,15,31,64,127,257,511] do
    let plan := Joint.schedule 2 3 1 w
    let make := fun n => (List.range n).map fun i => UInt8.ofNat (7*i+9)
    let mut cuts := 0
    let mut nonempty := 0
    let mut other := 0
    let mut changed := 0
    let mut rolled := 0
    for n in [0,1,2,w/2,w,w+3] do
      let a := Buffer.start plan (make n)
      let xs := make (w+13)
      let full := Buffer.commit a.control ((stage a).append xs)
      for cut in [0:xs.length+1] do
        let part := Buffer.commit a.control ((stage a).append (xs.take cut))
        let rest := Buffer.commit part.control ((stage part).append (xs.drop cut))
        unless rest.control == full.control && rest.ring == full.ring do
          throw <| IO.userError "release"
        cuts := cuts+1
        if cut > 0 then nonempty := nonempty+1
        if cut < xs.length then other := other+1
        if part.ring.cells.size < rest.ring.cells.size then changed := changed+1
        if w < n+cut then rolled := rolled+1
    IO.println s!"{w},6,{cuts},{nonempty},{other},{changed},{rolled}"

end Experiments.NWCommitStudy
