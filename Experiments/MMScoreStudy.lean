import RCompress.Formats.Brotli.Snapshots.Order.AdditiveObjective

namespace Experiments.MMScoreStudy

open RCompress RCompress.Brotli RCompress.Brotli.Snapshots
open RCompress.Brotli.Snapshots.OrderDP

def run : IO Unit := do
  IO.println "labels,trials,maximumGap,changed,reverseLower"
  for n in [:17] do
    let xs := List.range n
    let mut gap := 0
    let mut changed := 0
    let mut lower := 0
    for i in [:256] do
      let gain := fun m : Nat => ((m%257)*7+i*11+(m%113)*i)%71
      let a := objective gain xs
      let b := objective gain xs.reverse
      unless score gain xs.reverse == a && score gain xs == b &&
          key xs == key xs.reverse do throw <| IO.userError "orientation"
      if a != b then changed := changed+1
      if b < a then lower := lower+1
      gap := max gap (max (a-b) (b-a))
    IO.println s!"{n},256,{gap},{changed},{lower}"

end Experiments.MMScoreStudy
