import RCompress.Algorithms.Reservation.BinaryPredecessor

namespace Experiments.NODoubleStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Inverse

def run : IO Unit := do
  IO.println "bits,lower,upper,queries,depthChecks,parentChecks"
  for k in [0,1,2,3,4,7,8,12,15,16,20,23,24,31,32,62,63,64,127] do
    let low := 2^k-1
    let high := 2^(k+1)-2
    let ns := (if k ≤ 12 then List.range' low (high+1-low) else
      [low,low+1,(low+high)/2,high-1,high])
    let mut checks := 0
    for v in ns do
      let xs := Binary.schedule v
      unless xs.length == k && Binary.depth v == k do throw <| IO.userError "level"
      for y in xs do
        unless ((y+1) >>> 1) == Binary.previous y+1 do throw <| IO.userError "half"
        checks := checks+1
    IO.println s!"{k},{low},{high},{ns.length},{ns.length},{checks}"

end Experiments.NODoubleStudy
