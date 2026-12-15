import RCompress.Experiments.SurplusTokens

namespace RCompress.Deflate.Surplus
open LZ Wire PrefixCode PrefixCode.Dual RCompress.Deflate.Dynamic

def copies (k : Nat) (xs : List Nat) := xs.flatMap (fun i => List.replicate (k*scales i) i)
def last (merged : Bool) := if merged then 284 else 285

theorem digits (k : Nat) :
    ((digitBlock k).map Token.lit).map Training.symbol = copies k (List.range 14) := by
  rw [digitBlock,List.map_map,List.map_flatMap,copies]
  simp only [List.flatMap_def]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro i hit
  have le := List.mem_range.mp hit
  simp only [Function.comp_apply,List.map_replicate,Training.symbol,UInt8.toNat_ofNat',
    Nat.mod_eq_of_lt (by omega : i < 2^8)]

theorem events (k : Nat) (merged : Bool) :
    Training.left (symbols k merged) = copies k primary ++ [last merged,256] := by
  have w : lengthSymbol 257 = 284 := by decide +kernel
  have sc : scales 284 = 1 := by decide +kernel
  have m : copies k primary = copies k (List.range 14) ++ List.replicate k 284 := by
    simp [copies,primary,sc]
  rw [Training.left,symbols,List.map_append,digits,m]
  cases merged <;> simp [matchesAt,List.map_replicate,Training.symbol,w,Variant.last_index.1,last]

theorem seen {k : Nat} (pos : 0 < k) (merged : Bool) (i : Nat) :
    i ∈ Training.left (symbols k merged) ↔ i ∈ support merged := by
  have eq : i ∈ copies k primary ↔ i ∈ primary := by
    rw [copies,List.mem_flatMap]
    constructor
    · rintro ⟨u,yes,hit⟩;rwa [List.eq_of_mem_replicate hit]
    · intro hit
      have live : 0 < scales i := by
        have cond : i < 14 ∨ i = 284 := by simpa [primary] using hit
        rw [scales,ite_eq_left cond]
        exact Nat.two_pow_pos _
      exact ⟨i,hit,List.mem_replicate.mpr ⟨Nat.ne_of_gt (Nat.mul_pos pos live),rfl⟩⟩
  rw [events,List.mem_append,eq]
  cases merged <;> simp [support,last,primary] <;> grind

end RCompress.Deflate.Surplus
