import RCompress.Algorithms.Reservation.PriceConstraints
import RCompress.Algorithms.Reservation.ExtendRecord

namespace Experiments.NTStretchStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Regret
open RCompress.LZ.Reservation.Regret.Levels

def run : IO Unit := do
  IO.println "layer,lower,upper,targets,firstStopChecks,totalRegret,prefixRegret,maxRegret"
  let s := Levels.twice
  let p := fixed 2 3 4
  for k in [0:15] do
    let j := edge s k
    let a := Levels.chain s j
    let upper := edge s (k+1)
    let mut total := 0
    let mut peak := 0
    let mut checks := 0
    let mut prev := 0
    for i in [0:a.length] do
      let w := a.drop i
      let n := top w.tail+1
      prev := max prev (w.sum-Levels.fee s n)
    unless prev == j-k do throw <| IO.userError "prefix"
    for v in [j+1:upper+1] do
      let xs := v::a
      let terminal := xs.sum-Levels.fee s (j+1)
      unless accepts p xs && max prev terminal == v-(k+1) do
        throw <| IO.userError "maximum"
      checks := checks+1
      total := total+terminal
      peak := max peak terminal
    IO.println s!"{k+1},{j+1},{upper},{upper-j},{checks},{total},{prev},{peak}"

end Experiments.NTStretchStudy
