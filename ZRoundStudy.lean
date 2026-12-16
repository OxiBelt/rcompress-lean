import RCompress.Formats.Zstd.Joint.ProbeSynthesis

open RCompress Zstd.Joined.Stored.Compact.Layout.SIMD Optimal

namespace ZRoundStudy

def all (k : Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | d+1 => (List.range (k+1)).flatMap fun w => (all k d).map (w::·)

end ZRoundStudy

def main : IO Unit := do
  IO.println "lanes,rounds,schedules,checks,capacity_at_8,capacity_at_12"
  for k in [0,1,2,3,5,7] do
    for d in [:6] do
      let brute := ZRoundStudy.all k d
      let row := layer k 12 d
      for m in [:13] do
        let answer := row[m]?.getD []
        let feasible := brute.filter fun t => decide (t.sum ≤ m)
        unless answer.length == d && answer.sum ≤ m && answer.all (· ≤ k) &&
            (feasible.map capacity).max? == some (capacity answer) do
          throw <| IO.userError "optimum"
      let a := capacity (row[8]?.getD [])
      let b := capacity (row[12]?.getD [])
      IO.println s!"{k},{d},{brute.length},13,{a},{b}"
