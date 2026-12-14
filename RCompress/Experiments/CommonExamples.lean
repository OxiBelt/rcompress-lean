import RCompress.Cost.MaximumCut

namespace RCompress.Brotli.Common.Examples
open Retention Resize

def static (i d t : Nat) : Client :=
  Client.source i 14 d [⟨size i+t,size i+d+1⟩]

def pair (d t : Nat) := [static 10 d t, static 11 d t]

theorem only_endpoint :
    let roll := reduce 2048 (pair 2048 2048)
    roll.interior = .blocked ∧ roll.last = 2048 ∧
    roll.admit 2048 ∧ roll.admit 1024 = false := by decide +kernel

theorem disjoint_goals :
    optimalCut 3072 [static 10 3072 3073] = 3072 ∧
    optimalCut 3072 [static 11 3072 3073] = 2048 ∧
    optimalCut 3072 (pair 3072 3073) = 0 := by decide +kernel

/-- Knowing just the two maxima cannot answer a merge query.
    The retained constraints differ below their equal maxima. -/
theorem alone_insufficient :
    let a := static 10 2048 2048
    let b := static 11 2048 2048
    let c := Client.source 10 14 2048 [⟨0,1024⟩]
    optimalCut 2048 [a] = optimalCut 2048 [b] ∧
    optimalCut 2048 [a,c] = 1024 ∧ optimalCut 2048 [b,c] = 0 := by decide +kernel

end RCompress.Brotli.Common.Examples
