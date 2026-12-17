import RCompress.Algorithms.Reservation.Twice
import RCompress.Algorithms.Reservation.UniformSchedule
import RCompress.Algorithms.Reservation.BinaryPredecessor
import RCompress.Algorithms.Reservation.AdvanceControl

namespace Experiments.NWStepStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Buffer

def run : IO Unit := do
  IO.println "w,kind,stops,replacements,idle,emptyRequests,fullRequests,leaps"
  for w in [0,1,2,3,7,15,31,32,257,4096,32768,131072] do
    for (name,xs) in [("offline",Inverse.Binary.schedule w),("minimax",Joint.schedule 2 3 1 w),
        ("powers",doubling w),("single",if w == 0 then [] else [w])] do
      let mut c := Buffer.init xs
      let mut changed := 0
      let mut waiting := 0
      let mut empty := 0
      let mut complete := 0
      let mut large := 0
      for i in [0:w+16] do
        let next := request c (min w i)
        if next.bill.held != c.bill.held then
          unless i == c.bill.held && i < w && i < next.bill.held do
            throw <| IO.userError "early"
          changed := changed+1
          if i+1 < next.bill.held then large := large+1
        else waiting := waiting+1
        if c.pending.isEmpty then empty := empty+1
        if w ≤ i then complete := complete+1
        c := next
      unless changed == xs.length && c.bill.writes == xs.sum do throw <| IO.userError "bill"
      IO.println s!"{w},{name},{w+16},{changed},{waiting},{empty},{complete},{large}"

end Experiments.NWStepStudy
