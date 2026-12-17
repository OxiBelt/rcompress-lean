import RCompress.Algorithms.Reservation.PriceConstraints
import RCompress.Algorithms.Reservation.OracleMinimum
import RCompress.Algorithms.Reservation.AffordableRow

namespace Experiments.NNProbeStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Plan

def run : IO Unit := do
  IO.println "held,peak,writes,queries,witnesses,misses,laterChecks"
  for h in [1:5] do
    for a in [1:6] do
      for r in [1:7] do
        let p := fixed h a r
        let mut t := seed
        let mut hits := 0
        let mut tests := 0
        let mut later := 0
        for i in [1:10] do
          let paths := candidates p i
          let mut any := false
          for j in [0:i] do
            let found := Plan.test p t j
            unless found == paths.any (fun xs => top xs.tail == j) do
              throw <| IO.userError "predecessor"
            tests := tests+1
            if found then
              hits := hits+1
              any := true
            else
              for z in [i+1:11] do
                unless !(decide (Can p j (row t j).spent z)) do
                  throw <| IO.userError "resurrection"
                later := later+1
          unless any == !paths.isEmpty do throw <| IO.userError "exhaustion"
          let some xs := paths.minOn? List.sum | break
          t := t.push (entry xs)
        IO.println s!"{h},{a},{r},{tests},{hits},{tests-hits},{later}"

end Experiments.NNProbeStudy
