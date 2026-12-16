import RCompress.Algorithms.Waves.PreferenceKey
import RCompress.Algorithms.Waves.DownwardComparisons

open RCompress.LZ.Wave Preference.Demo

def main : IO Unit := do
  IO.println "n,groups,cut,filtered,kept_before,kept_after,tests_before,tests_after"
  for n in [1,4,16,32,128] do
    for m in [1,7,31,127] do
      let xs := sample n m 13
      let cost := order.cost xs
      for cut in [0,1,3,7] do
        let keep (x : Item) := decide (x.score < cut)
        let ys := xs.filter keep
        let calls := order.cost ys
        let a := order.prune xs
        let b := order.prune ys
        unless calls ≤ cost && b == a.filter keep do throw <| IO.userError "downward"
        IO.println s!"{n},{m},{cut},{ys.length},{a.length},{b.length},{cost},{calls}"
