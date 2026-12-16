import RCompress.Algorithms.Waves.ProbeCellCount

namespace RCompress.LZ.Wave.Joint.Probe.Normal.DP
variable {n i m : Nat}

def subset (n m : Nat) := (edges n).filter (bits n m)

def clear (m : Nat) : Key n → Nat
  | none => m
  | some j => m ^^^ 2^j.val

theorem descends (on : m.testBit i) : m ^^^ 2^i < m := by
  have masked : m &&& (m ^^^ 2^i) = m ^^^ 2^i := by
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases h : i = j
    · subst j
      simp [on]
    · simp [Nat.testBit_two_pow_of_ne h]
  have le : m ^^^ 2^i ≤ m := by rw [← masked];exact Nat.and_le_left
  have ne : m ^^^ 2^i ≠ m := by
    intro eq
    have check := congrArg (fun k => Nat.testBit k i) eq
    simp [on] at check
  omega

theorem earlier {j : Key n} (seen : j ∈ subset n m) :
    clear m j < m ∧ subset n (clear m j) = (subset n m).erase j := by
  obtain ⟨mem,test⟩ := List.mem_filter.mp seen
  cases j with
  | none => exact (header n mem).elim
  | some j =>
    have on : m.testBit j.val := test
    refine ⟨descends on,?_⟩
    have nd : (subset n m).Nodup := (distinct n).filter _
    rw [nd.erase_eq_filter,subset,subset,List.filter_filter]
    apply List.filter_congr
    intro v hit
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hit
    by_cases eq : j = a
    · subst a
      simp [bits,clear,on]
    · have diff : j.val ≠ a.val := fun h => eq (Fin.ext h)
      simp [bits,clear,Nat.testBit_two_pow_of_ne diff,Ne.symm eq]

theorem top (n : Nat) : subset n (2^n-1) = edges n := by
  apply List.filter_eq_self.mpr
  intro j hit
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp hit
  simp [bits,Nat.testBit_two_pow_sub_one,a.isLt]

theorem empty_mask (n : Nat) : subset n 0 = [] := by
  apply List.filter_eq_nil_iff.mpr
  intro j _
  cases j <;> simp [bits]

theorem present {j : Fin n} : some j ∈ subset n m ↔ m.testBit j.val := by
  rw [subset,List.mem_filter,and_iff_right (edge_mem j)]
  rfl

theorem identified (lo : i < 2^n) (hi : m < 2^n) (eq : subset n i = subset n m) : i = m := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases short : j < n
  · have key := @present n i ⟨j,short⟩
    rw [eq,present] at key
    exact Bool.eq_iff_iff.mpr key.symm
  · have factor : 2^n ≤ 2^j := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le lo factor),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hi factor)]

end RCompress.LZ.Wave.Joint.Probe.Normal.DP
