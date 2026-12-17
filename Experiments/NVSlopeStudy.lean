import RCompress.Algorithms.Reservation.SupportingWeights

namespace Experiments.NVSlopeStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Regret
open RCompress.LZ.Reservation.Regret.Levels
open RCompress.LZ.Reservation.Regret.Levels.Trade
open RCompress.LZ.Reservation.Regret.Levels.Trade.Bits

def run : IO Unit := do
  IO.println "writeGap,excessGap,weights,firstWins,secondWins,ties,strictlyPositive"
  for x in [0,1,2,3,7,16,127,1024,2^62] do
    for y in [0,1,2,3,7,16,31,64] do
      let u : Point := ⟨0,23,17+y⟩
      let v : Point := ⟨1,23+x,17⟩
      let mut left := 0
      let mut right := 0
      let mut both := 0
      for a in [0:17] do
        for b in [0:17] do
          let w := (a,b)
          let lo := decide (prefers w u v)
          let hi := decide (prefers w v u)
          unless lo == decide (Bits.prior w (turn v u)) && hi == decide (Bits.prior (turn v u) w) do
            throw <| IO.userError "orientation"
          if lo && hi then both := both+1
          else if lo then left := left+1
          else right := right+1
      IO.println s!"{x},{y},289,{left},{right},{both},256"

end Experiments.NVSlopeStudy
