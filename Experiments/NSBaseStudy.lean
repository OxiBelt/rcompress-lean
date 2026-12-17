import RCompress.Algorithms.Reservation.PriceConstraints
import RCompress.Algorithms.Reservation.OfflineProfile

namespace Experiments.NSBaseStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Regret

def run : IO Unit := do
  IO.println "v,h,p,r,checked,oracleChecks,terminal,sourceProbes"
  for v in [0,1,2,3,11,31,64,127,511,4096,32768] do
    for (h,b,r) in [(1,2,v+1),(2,3,4),(3,4,4),(7,8,8)] do
      let p := fixed h b r
      match hit : Plan.build p v with
      | .error _ => throw <| IO.userError "availability"
      | .ok s =>
        let c := profile hit
        let mut checks := 0
        for n in [0:v+2] do
          unless c.amount n == (Plan.row s.rows (min n v)).spent && c.amount n ≤ c.amount (n+1) do
            throw <| IO.userError "profile"
          if n ≤ v && n ≤ 11 then
            unless c.amount n == baseline p n do throw <| IO.userError "oracle"
            checks := checks+1
        IO.println s!"{v},{h},{b},{r},{v+2},{checks},{c.amount v},{s.probes}"

end Experiments.NSBaseStudy
