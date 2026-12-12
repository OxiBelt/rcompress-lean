import RCompress.Algorithms.Longer

namespace RCompress.LZ

def probes (a : Buffer) (i j k u : Nat) :=
  if k < u then
    1 + if a[i+k]? = a[j+k]? then
      checked a i j k + if compareAt a i j k = k then checked a (i+k+1) (j+k+1) (u-(k+1))
        else 0
    else 0
  else 0

variable {a : Buffer} {i j k u : Nat}

theorem lcp_cut (a : Buffer) (i j k u : Nat) :
    lcp a i j (min k u) = min k (lcp a i j u) := by
  have eq (n : Nat) :
      n ≤ lcp a i j (min k u) ↔ n ≤ min k (lcp a i j u) := by
    simp only [Nat.le_min,lcp_iff,and_assoc]
  exact Nat.le_antisymm ((eq _).mp (Nat.le_refl _)) ((eq _).mpr (Nat.le_refl _))

theorem probes_gain (better : k < compareAt a i j u) :
    probes a i j k u = checked a i j u := by
  obtain ⟨⟨lo,hit⟩,pre⟩ := gain_iff.mp better
  have cont := continue_eq (show k+1 ≤ u by omega) (joined (verified.mp pre) hit)
  rw [loop_eq,compare_eq] at cont
  rw [probes,ite_eq_left lo,ite_eq_left hit,ite_eq_left pre,check_count,check_count,check_count]
  rw [compare_eq] at pre
  rw [Nat.add_assoc i k 1,Nat.add_assoc j k 1]
  omega

theorem probe_profile (a : Buffer) (i j k u : Nat) :
    probes a i j k u =
    if u ≤ k then 0
    else if a[i+k]? ≠ a[j+k]? then 1
    else if k < lcp a i j u then checked a i j u else checked a i j u + 1 := by
  by_cases full : u ≤ k
  · simp [probes,full,Nat.not_lt_of_ge full]
  rw [ite_eq_right full]
  have lt : k < u := by omega
  by_cases point : a[i+k]? = a[j+k]?
  · rw [ite_eq_right (not_not_intro point)]
    split
    next larger => exact probes_gain (by rwa [compare_eq])
    next small =>
      have miss : ¬compareAt a i j k = k := by
        intro hit
        have := (gain_iff (u := u)).mpr ⟨⟨lt,point⟩,hit⟩
        rw [compare_eq] at this
        omega
      have equal := lcp_cut a i j k u
      rw [Nat.min_eq_left (Nat.le_of_lt lt)] at equal
      rw [compare_eq] at miss
      rw [probes,ite_eq_left lt,ite_eq_left point,compare_eq,ite_eq_right miss,
        check_count,check_count]
      omega
  · simp [probes,lt,point]

theorem probes_cap (a : Buffer) (i j k u : Nat) :
    probes a i j k u ≤ u ∧ probes a i j k u ≤ checked a i j u + 1 := by
  have exclude : k < u → a[i+k]? = a[j+k]? → lcp a i j u ≠ k := by
    intro less point eq
    have upto := (lcp_iff.mp (Nat.le_of_eq eq.symm)).2
    have t : k+1 ≤ lcp a i j u := lcp_iff.mpr ⟨less,joined upto point⟩
    omega
  rw [probe_profile,check_count]
  split
  · omega
  next under =>
    split
    · omega
    next matchAt =>
      have := exclude (by omega) (Classical.byContradiction matchAt)
      split <;> omega

theorem win (m : Nat) :
    let a := (List.replicate m 0 ++ [1] ++ List.replicate (m+1) 0 : Bytes).toArray
    probes a 0 (m+1) m (m+1) = 1 ∧ checked a 0 (m+1) (m+1) = m+1 := by
  intro a
  have equal : Agrees a 0 (m+1) m := by
    intro i lt
    have len : (List.replicate m (0 : UInt8) ++ [1]).length = m+1 := by simp
    unfold a
    rw [List.getElem?_toArray,List.getElem?_toArray,Nat.zero_add,
      List.getElem?_append_left (by omega),List.getElem?_append_left (by simp [lt]),
      List.getElem?_append_right (by omega),len,Nat.add_sub_cancel_left]
    simp [lt,show i < m+1 by omega]
  have diff : a[0+m]? ≠ a[m+1+m]? := by
    unfold a
    simp only [List.getElem?_toArray,Nat.zero_add]
    have len : (List.replicate m (0 : UInt8) ++ [1]).length = m+1 := by simp
    rw [List.getElem?_append_left (by omega),List.getElem?_append_right (by simp),
      List.getElem?_append_right (by omega),len,Nat.add_sub_cancel_left]
    simp
  have le : m ≤ lcp a 0 (m+1) (m+1) := lcp_iff.mpr ⟨by omega,equal⟩
  rw [probe_profile,ite_eq_right (by omega),ite_eq_left diff,check_count]
  omega

theorem loss :
    let a := #[0,1,2,9,1,2]
    probes a 0 3 2 3 = 2 ∧ checked a 0 3 3 = 1 := by decide +kernel

end RCompress.LZ
