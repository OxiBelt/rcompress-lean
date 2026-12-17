import RCompress.Algorithms.Reservation.SeedScheduled

namespace Experiments.NYSeedStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Buffer
open RCompress.LZ.Reservation.Scheduled

def run : IO Unit := do
  IO.println "w,prior,policy,retained,held,serialAllocations,serialSlotWrites,oneStepWrites"
  for w in [0,1,2,7,8,31,63,256,32768] do
    for n in [0,1,2,3,31,127,w/2,w-1,w,w+1,w+64] do
      let h := (List.range n).map fun i => UInt8.ofNat (19*i+31)
      for s in [Strategy.terminal,.minimax,.powers] do
        let a := Scheduled.seed s w h
        let targeted := retain w h
        let price := atDemand targeted.length (s.plan w)
        unless a.ring.retained == targeted && a.ring.used == targeted.length &&
            a.control.bill == price do throw <| IO.userError "seed"
        let count := (s.plan w).length-a.control.pending.length
        IO.println s!"{w},{n},{repr s},{targeted.length},{price.held},{count},{price.writes},{a.ring.cells.size}"

end Experiments.NYSeedStudy
