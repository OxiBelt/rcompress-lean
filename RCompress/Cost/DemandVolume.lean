import RCompress.Cost.DemandRegion

namespace RCompress.LZ.Demand.Chain

theorem plus (l m : Nat) : volume l (m+1) = min l (m+1) + volume l m := by
  simp only [volume,List.range_succ_eq_map,List.map_cons,List.map_map,Function.comp_def,
    Nat.sub_zero,Nat.succ_sub_succ_eq_sub,List.sum_cons]

theorem early {m l : Nat} (small : m ≤ l) : 2 * volume l m = m*(m+1) := by
  induction m with
  | zero => simp [volume]
  | succ m ih =>
    rw [plus,Nat.min_eq_right small,Nat.mul_add,ih (by omega),
      Nat.mul_succ (m+1),Nat.succ_mul m (m+1)]
    omega

theorem full (l more : Nat) :
    volume l (l+more) = volume l l + more*l := by
  induction more with
  | zero => simp
  | succ m ih =>
    rw [← Nat.add_assoc,plus,Nat.min_eq_left (by omega : l ≤ l+m+1),ih,Nat.succ_mul]
    omega

/-- Compared to one job per output byte, only the last l tokens save
    work, independent of how much longer the trace is. -/
theorem dense {l m : Nat} (large : l ≤ m) :
    2*(m*l - volume l m) = l*(l-1) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le large
  rw [full,Nat.add_mul]
  have eq := early (Nat.le_refl l)
  have sq : l ≤ l*l := by
    by_cases zero : l = 0
    · simp [zero]
    · exact Nat.le_mul_of_pos_left _ (by omega)
  rw [Nat.mul_succ] at eq
  rw [Nat.mul_sub l l 1,Nat.mul_one]
  omega

theorem cost (l m : Nat) (bound : l ≤ m) :
    2 * volume l m + l*(l-1) = 2*(m*l) := by
  have e := dense bound
  by_cases zero : l = 0
  · subst l;simp [volume,List.map_const']
  have h := full l (m-l)
  rw [Nat.add_sub_of_le bound] at h
  have s := early (Nat.le_refl l)
  rw [Nat.mul_succ] at s
  have le : l ≤ l*l := Nat.le_mul_of_pos_left l (by omega)
  rw [Nat.sub_mul] at h
  have := Nat.mul_le_mul_right l bound
  omega

theorem sharp : volume 258 516 = 99975 := by
  have h := cost 258 516 (by decide)
  generalize volume 258 516 = v at h ⊢
  omega

end RCompress.LZ.Demand.Chain
