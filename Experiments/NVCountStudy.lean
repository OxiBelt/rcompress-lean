import RCompress.Algorithms.Reservation.EfficientCount

namespace Experiments.NVCountStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Regret
open RCompress.LZ.Reservation.Regret.Levels
open RCompress.LZ.Reservation.Regret.Levels.Trade
open RCompress.LZ.Reservation.Regret.Levels.Trade.Bits

def run : IO Unit := do
  IO.println "k,cases,interiorOnes,chosen,minimum,maximum"
  for k in [1:17] do
    let mut ones := 0
    let mut kept := 0
    let mut low := k
    let mut high := 0
    for v in [2^k-1:2^(k+1)-1] do
      let size := (Bits.positions v).length
      let bits := middle v
      unless size+bits == k do throw <| IO.userError "partition"
      ones := ones+bits
      kept := kept+size
      low := min low size
      high := max high size
    IO.println s!"{k},{2^k},{ones},{kept},{low},{high}"

end Experiments.NVCountStudy
