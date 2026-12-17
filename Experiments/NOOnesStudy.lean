import RCompress.Algorithms.Reservation.BinaryPrice

namespace Experiments.NOOnesStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Inverse

def run : IO Unit := do
  IO.println "lower,upper,queries,totalWrites,populations,events,naiveTwice,correction"
  let .ok s := Plan.build (fixed 2 3 4) 131072 | throw <| IO.userError "table"
  for k in [0:18] do
    let low := 2^k-1
    let high := min (2^(k+1)-2) 131072
    let mut fee := 0
    let mut ones := 0
    let mut depths := 0
    let mut baseline := 0
    for v in [low:high+1] do
      let value := Binary.price v
      unless value == (Plan.row s.rows v).spent && Binary.depth v == k &&
          value+Binary.ones (v+1)+k == 2*v+1 do throw <| IO.userError "closed"
      fee := fee+value
      ones := ones+Binary.ones (v+1)
      depths := depths+k
      baseline := baseline+2*v
    IO.println s!"{low},{high},{high+1-low},{fee},{ones},{depths},{baseline},{baseline-fee}"

end Experiments.NOOnesStudy
