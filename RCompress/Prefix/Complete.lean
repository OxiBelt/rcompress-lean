import RCompress.Prefix.PackageTie

namespace RCompress.PrefixCode.PM

theorem contribution (ls : List Nat) (k b : Nat) :
    used (k::ls) b = used ls b + (if 0 < k ∧ k ≤ b then 2^(b-k) else 0) := by
  induction b with
  | zero =>
    rw [used,used,ite_eq_right (by omega)]
  | succ b ih =>
    rw [used,ih,used,List.count_cons]
    by_cases same : k = b+1
    · subst k;simp [show ¬ b+1 ≤ b by omega,Nat.add_assoc]
    · by_cases old : 0 < k ∧ k ≤ b
      · have bound : 0 < k ∧ k ≤ b+1 := by omega
        rw [ite_eq_left old,ite_eq_left bound,ite_eq_right (by simpa using same),
          show b+1-k = b-k+1 by omega,Nat.pow_succ]
        omega
      · rw [ite_eq_right old,ite_eq_right (by simpa using same),ite_eq_right (by omega)]
        omega

theorem occupancy {ls : List Nat} {b : Nat} (depth : ∀ k ∈ ls, 0 < k ∧ k ≤ b) :
    used ls b = area b ls := by
  induction ls with
  | nil =>
    have eq : used [] b = 0 := by induction b <;> simp [used, *]
    exact eq
  | cons k ls ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp depth
    rw [contribution,ite_eq_left head,ih tail,area_cons,Nat.add_comm]

/-- A complete, active alphabet in numeric symbol order. -/
structure Complete (n b : Nat) (ls : List Nat) : Prop where
  size : ls.length = n
  active : ∀ k ∈ ls, 0 < k ∧ k ≤ b
  filled : used ls b = 2^b

theorem Complete.fits {ls : List Nat} {n b : Nat} (ok : Complete n b ls) : Fits ls b :=
  ⟨Nat.le_of_eq ok.filled,fun _ m => (ok.active _ m).2⟩

theorem complete_of_kraft {ls : List Nat} {n b : Nat}
    (ok : Kraft n b ls) (many : 2 ≤ n) (sat : area b ls = 2^b) : Complete n b ls := by
  have positive := fun k (m : k ∈ ls) => And.intro (ok.positive many m) (ok.depth k m)
  exact ⟨ok.size,positive,(occupancy positive).trans sat⟩

theorem Complete.kraft {ls : List Nat} {n b : Nat} (ok : Complete n b ls) : Kraft n b ls :=
  ⟨ok.size,ok.fits.2,by rw [← occupancy ok.active,ok.filled];exact Nat.le_refl _⟩

end RCompress.PrefixCode.PM
