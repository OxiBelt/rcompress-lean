import RCompress.Cost.GroupMinimum

namespace RCompress.Brotli.Common

def probe (d c : Nat) : Client := ⟨10,62,⟨0,d-c,false,.absent⟩⟩

theorem probe_valid (d c : Nat) : (probe d c).Valid d := by
  simp [probe,Client.Valid,Retention.Budget.Valid,Retention.Words.movable]

theorem probe_test {d c : Nat} (small : c ≤ d) (k : Nat) :
    (probe d c).Has d k ↔ k ≤ c := by
  rw [Client.plain (probe_valid ..) (by rfl)]
  change k ≤ d-(d-c) ↔ _
  omega

theorem probe_max {d c : Nat} {xs : List Client}
    (ok : Valid d xs) (small : c ≤ d) :
    optimalCut d (xs++[probe d c]) = c ↔ Supports d c xs := by
  have valid : Valid d (xs++[probe d c]) := by
    rw [Valid,List.forall_mem_append,List.forall_mem_singleton]
    exact ⟨ok,probe_valid ..⟩
  have combined (k : Nat) :
      Supports d k (xs++[probe d c]) ↔ Supports d k xs ∧ k ≤ c := by
    simp only [Supports,List.forall_mem_append,List.forall_mem_singleton,probe_test small,and_assoc]
  obtain ⟨yes,high⟩ := optimal valid
  constructor
  · intro eq
    rw [eq] at yes
    exact ((combined c).mp yes).1
  · intro yesAt
    exact Nat.le_antisymm ((combined _).mp yes).2
      (high c ((combined c).mpr ⟨yesAt,Nat.le_refl _⟩))

/-- An aggregator asked for just the maximum after arbitrary future
    insertions must retain enough to answer every feasibility query. -/
theorem extensible {n : Nat} (store : List Client → BitVec n)
    (preserves : ∀ x y, Valid Witness.dictionary x → Valid Witness.dictionary y →
      store x = store y → ∀ z : Client, z.Valid Witness.dictionary →
      optimalCut Witness.dictionary (x++[z]) = optimalCut Witness.dictionary (y++[z])) :
    68 ≤ n := by
  apply Witness.minimum store
  intro x y hx hy eq c le
  rw [← probe_max hx le,← probe_max hy le,preserves _ _ hx hy eq _ (probe_valid ..)]

def result (d : Nat) (xs : List Client) := BitVec.ofNat 62 (optimalCut d xs)

theorem result_ok {d : Nat} {xs : List Client} (ok : Valid d xs) (bound : d < 2^62) :
    (result d xs).toNat = optimalCut d xs := by
  have small := Nat.lt_of_le_of_lt (optimal ok).1.1 bound
  rw [result,BitVec.toNat_ofNat,Nat.mod_eq_of_lt small]

theorem final_only {n : Nat} (store : List Client → BitVec n)
    (preserves : ∀ x y, Valid Witness.dictionary x → Valid Witness.dictionary y →
      store x = store y → optimalCut Witness.dictionary x = optimalCut Witness.dictionary y) :
    62 ≤ n := by
  let d := Witness.dictionary
  let enc (i : Fin (d+1)) := [probe d i.val]
  have ok (i : Fin (d+1)) : Valid d (enc i) := List.forall_mem_singleton.mpr (probe_valid ..)
  have eq (i : Fin (d+1)) : optimalCut d (enc i) = i.val :=
    (probe_max (xs := []) (by simp [Valid]) (Nat.le_of_lt_succ i.isLt)).mpr
      ⟨Nat.le_of_lt_succ i.isLt,by simp⟩
  have bound : d+1 ≤ 2^n := by
    apply (Numbering.numbers (d+1) (Nat.succ_pos _)).minimum (fun i => (store (enc i)).toNat) _
    · exact fun i => (store _).isLt
    · intro i j he
      have same := preserves _ _ (ok i) (ok j) (BitVec.eq_of_toNat_eq he)
      exact Fin.ext ((eq i).symm.trans (same.trans (eq j)))
  by_cases le : n ≤ 61
  · have := Nat.pow_le_pow_right (by decide : 0 < 2) le
    unfold d Witness.dictionary at bound;omega
  · omega

end RCompress.Brotli.Common
