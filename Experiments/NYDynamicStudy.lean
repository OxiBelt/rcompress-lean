import RCompress.Algorithms.Reservation.GrowthDynamic
import RCompress.Experiments.Wrappers

namespace Experiments.NYDynamicStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Buffer
open RCompress.LZ.Reservation.Scheduled

def run : IO Unit := do
  IO.println "size,prior,matches,output,wire,checks,rawRoundTrips,zlibRoundTrips,gzipRoundTrips"
  for n in [0,1,2,3,7,8,15,16,31,63,127] do
    for prior in [0,1,7,31] do
      let dict := (List.range prior).map fun i => UInt8.ofNat (i*173+3)
      let preset := if prior == 0 then none else some dict
      let init := if prior == 0 then [Token.lit 83] else []
      let ts := init ++ (List.range n).map fun i =>
        if i%3 == 1 then Token.lit (UInt8.ofNat i) else .copy 1 (3+i%7)
      let .ok (xs,_) := feed Deflate.limits (LZ.start Deflate.limits dict 4096) ts |
        throw <| IO.userError "script"
      let raw := Deflate.Training.raw ts
      let z := Zlib.wrap preset 2 xs raw
      let g := Gzip.wrap Experiments.Wrappers.metadata xs raw
      let mut tries := 0
      let mut members := 0
      for s in [Strategy.terminal,.minimax,.powers] do
        for k in [1,7,64] do
          unless Raw.parse s k .complete 8 32768 dict xs.length (raw++[17,34]) == some (xs,[17,34]) &&
              Wrapped.decode s k 16 preset xs.length z == some xs do throw <| IO.userError "body"
          if prior == 0 then
            unless Members.decode s k 8 xs.length g == some xs do throw <| IO.userError "member"
            members := members+1
          tries := tries+1
      IO.println s!"{n},{prior},{n-(n+1)/3},{xs.length},{raw.length},{tries*2+members},{tries},{tries},{members}"

end Experiments.NYDynamicStudy
