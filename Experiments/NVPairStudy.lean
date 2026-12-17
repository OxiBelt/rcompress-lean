import RCompress.Algorithms.Reservation.PriceCrossover

namespace Experiments.NVPairStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Regret
open RCompress.LZ.Reservation.Regret.Levels
open RCompress.LZ.Reservation.Regret.Levels.Trade
open RCompress.LZ.Reservation.Regret.Levels.Trade.Bits

def run : IO Unit := do
  IO.println "profile,v,from,to,jump,writeIncrease,excessReduction,numerator,denominator"
  for (name,v) in [("short",56),("small",256),("deflate",32768),("frame",131072),("http",2^23),
      ("brotli",2^24-16),("large",2^62-16),("mixed",0x58a7acdd)] do
    let ks := Bits.positions v
    for (i,j) in ks.zip ks.tail do
      let a := atIndex v i
      let b := atIndex v j
      let delta := b.writes-a.writes
      let save := a.excess-b.excess
      unless b.parent-a.parent == 2^i && delta == 2^(i+1)-1 && save == j-i do
        throw <| IO.userError "increment"
      let gcd := Nat.gcd delta save
      IO.println s!"{name},{v},{i},{j},{b.parent-a.parent},{delta},{save},{delta/gcd},{save/gcd}"

end Experiments.NVPairStudy
