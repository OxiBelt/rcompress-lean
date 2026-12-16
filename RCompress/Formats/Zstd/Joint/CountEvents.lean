import RCompress.Formats.Zstd.Joint.FeasiblePrices
import RCompress.Formats.Zstd.Joint.PriceFactors

namespace RCompress.Zstd.Joined.Stored.Compact.Context
open Box

/-- A positive match count always starts at one. Moving towards the
    previous rise frees budget for literals and can only hurt the
    proposed replacement in the normalized sequence comparison. -/
def copyTrials (i : Nat) (a : Option Nat) :=
  (Kind.sequences.meter.trials (Kind.sequences.witness a+1) (i/3-1)).map (·+1)

theorem copy_space (i : Nat) (a : Option Nat) : (copyTrials i a).length ≤ 3 := by
  rw [copyTrials,List.length_map,Meter.trials]
  change (0 :: ([1-(Kind.sequences.witness a+1),128-(Kind.sequences.witness a+1),
    32512-(Kind.sequences.witness a+1)].filter _)).length ≤ 3
  rw [List.filter_cons,ite_eq_right (by simp),List.length_cons]
  exact Nat.succ_le_succ (List.length_filter_le ..)

theorem copy_range {i c : Nat} {a : Option Nat} (live : 4 ≤ i) (hit : c ∈ copyTrials i a) :
    0 < c ∧ c ≤ i/3 := by
  obtain ⟨p,mem,rfl⟩ := List.mem_map.mp hit
  have := Meter.inside _ mem
  omega

theorem earlier_rise {k : Kind} {a b : Option Nat} {c d : Nat}
    (le : d ≤ c) (fee : k.meter.pay (k.witness a+d) = k.meter.pay (k.witness a+c)) :
    adjustment k a b c ≤ adjustment k a b d := by
  have := k.meter.ordered (Nat.add_le_add_left le (k.witness b))
  rw [shifted,shifted]
  simp only [Meter.change,fee]
  omega

theorem fewer {i l c p : Nat} (active : Active i l c p) (a b : Option Nat) :
    ∃ d ∈ copyTrials i a, Active i l d p ∧ d ≤ c ∧
      adjustment .sequences a b c ≤ adjustment .sequences a b d := by
  let k := Kind.sequences
  obtain ⟨_,_,_,_,cap⟩ := bounds active
  have le : c-1 ≤ i/3-1 := by omega
  obtain ⟨q,hit,low,eq⟩ := k.meter.reaches (n := k.witness a+1) le
  unfold Active at active
  refine ⟨q+1,List.mem_map.mpr ⟨q,hit,rfl⟩,by unfold Active;omega,by omega,?_⟩
  apply earlier_rise (by omega : q+1 ≤ c)
  rwa [show k.witness a+1+q = k.witness a+(q+1) by omega,
       show k.witness a+1+(c-1) = k.witness a+c by omega] at eq

end RCompress.Zstd.Joined.Stored.Compact.Context
