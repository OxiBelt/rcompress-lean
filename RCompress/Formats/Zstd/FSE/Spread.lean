import Init

/-!
The RFC stride is odd for all supported accuracies. Multiplication by it
permutes the residue classes of the table. Filtering the reserved suffix
avoids a data-dependent skip loop during distribution.
-/
namespace RCompress.Zstd.FSE

def stride (log : Nat) := 2^log / 2 + 2^log / 8 + 3

def walk (log : Nat) :=
  (List.range (2^log)).map fun i => (stride log * i) % (2^log)

def spread (log rare : Nat) :=
  (walk log).filter fun i => decide (i < 2^log - rare)

variable {log : Nat}

theorem odd_stride (valid : 4 ≤ log) : stride log % 2 = 1 := by
  obtain ⟨k, h⟩ := Nat.pow_dvd_pow 2 valid
  rw [stride,h]
  omega

theorem coprime_stride (valid : 4 ≤ log) : Nat.Coprime (2^log) (stride log) := by
  apply Nat.Coprime.pow_left
  rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_rec, odd_stride valid, Nat.gcd_one_left]

theorem unique_step (valid : 4 ≤ log) {i j : Nat} (less : i < j) (bound : j < 2^log) :
    stride log * i % 2^log ≠ stride log * j % 2^log := by
  intro eq
  have div : 2^log ∣ stride log * (j-i) := by
    rw [Nat.mul_sub]
    have one := Nat.dvd_sub_mod (n := 2^log) (stride log * j)
    have two := Nat.dvd_sub_mod (n := 2^log) (stride log * i)
    rw [eq] at two
    have h := Nat.dvd_sub one two
    have le : stride log * j % 2^log ≤ stride log * i := by
      rw [← eq]
      exact Nat.mod_le _ _
    rwa [show stride log * j - stride log * i =
        (stride log * j - stride log * j % 2^log) -
        (stride log * i - stride log * j % 2^log) by omega]
  have := Nat.eq_zero_of_dvd_of_lt ((coprime_stride valid).dvd_of_dvd_mul_left div)
    (show j-i < 2^log by omega)
  omega

theorem walk_distinct (valid : 4 ≤ log) : (walk log).Nodup := by
  unfold walk List.Nodup
  rw [List.pairwise_map]
  apply List.Pairwise.imp_of_mem _ List.pairwise_lt_range
  intro i j _ hj lt
  exact unique_step valid lt (List.mem_range.mp hj)

theorem walk_range (log : Nat) : walk log ⊆ List.range (2^log) := by
  intro x hx
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
  exact List.mem_range.mpr (Nat.mod_lt _ (Nat.two_pow_pos _))

theorem walk_perm (valid : 4 ≤ log) : (walk log).Perm (List.range (2^log)) := by
  rw [List.perm_ext_iff_of_nodup (walk_distinct valid) List.nodup_range]
  intro x
  refine ⟨fun hx => walk_range log hx, ?_⟩
  intro hx
  by_cases mem : x ∈ walk log
  · exact mem
  · have nodup := List.nodup_cons.mpr ⟨mem, walk_distinct valid⟩
    have sub : x :: walk log ⊆ List.range (2^log) := by
      intro y hy
      rcases List.mem_cons.mp hy with rfl | h
      · exact hx
      · exact walk_range _ h
    have := nodup.length_le_of_subset sub
    simp [walk] at this
    omega

theorem spread_perm (valid : 4 ≤ log) (rare : Nat) :
    (spread log rare).Perm (List.range (2^log - rare)) := by
  have distinct : (spread log rare).Nodup := (walk_distinct valid).sublist List.filter_sublist
  rw [List.perm_ext_iff_of_nodup distinct List.nodup_range]
  intro x
  have mem := (walk_perm valid).mem_iff (a := x)
  simp only [spread,List.mem_filter,decide_eq_true_eq,mem,List.mem_range]
  omega

end RCompress.Zstd.FSE
