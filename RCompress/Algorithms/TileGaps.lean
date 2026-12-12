import RCompress.Algorithms.TileSearch

namespace RCompress.Brotli.Uniform.Tile

def excluded (p r : Nat) := r ≠ 0 ∧ (5 < r ∨ p < r+2 ∨ r+9 < p)

instance (p r : Nat) : Decidable (excluded p r) := by unfold excluded;infer_instance

def gap (n : Nat) := 2520 ∣ n+1 ∧ excluded 11 (n%11) ∧ excluded 13 (n%13)

instance (n : Nat) : Decidable (gap n) := by unfold gap;infer_instance

variable {n p : Nat}

theorem miss_period (lo : 3 ≤ p) (hi : p ≤ 14) :
    atPeriod n p = none ↔ excluded p (n%p) := by
  simp only [atPeriod,Valid,span,excluded]
  by_cases z : n%p = 0 <;> simp only [z,↓reduceIte] <;> split <;> simp <;> omega

theorem miss_all : best n = none ↔
    ∀ p, 3 ≤ p → p ≤ 14 → excluded p (n%p) := by
  rw [best_exact]
  constructor
  · intro miss p lo hi
    rw [← miss_period lo hi]
    cases e : atPeriod n p with
    | none => rfl
    | some t => exact False.elim (miss ⟨t,(period_sound e).1⟩)
  · rintro h ⟨t,ok⟩
    obtain ⟨lo,hi⟩ := span_bound ok.1
    obtain ⟨_,hit,_⟩ := representative ok
    rw [(miss_period lo hi).mpr (h _ lo hi)] at hit
    contradiction

theorem last_residue (pos : 0 < p) : p ∣ n+1 ↔ n%p = p-1 := by
  rw [Nat.dvd_iff_mod_eq_zero,← Nat.mod_add_mod n p 1]
  have := Nat.mod_lt n pos
  by_cases last : n%p+1 = p
  · rw [last,Nat.mod_self];omega
  · rw [Nat.mod_eq_of_lt (by omega : n%p+1 < p)]
    omega

theorem reduce_gaps (all : ∀ p, 3 ≤ p → p ≤ 14 → excluded p (n%p)) : 2520 ∣ n+1 := by
  have small (p : Nat) (lo : 3 ≤ p) (hi : p ≤ 7) : n%p = p-1 := by
    have ex := all p lo (by omega)
    have lt := Nat.mod_lt n (by omega : 0 < p)
    unfold excluded at ex
    omega
  have remain8 : n%8 = 7 := by
    have ex := all 8 (by decide) (by decide)
    have link := Nat.mod_mod_of_dvd n (by decide : 4 ∣ 8)
    rw [small 4 (by decide) (by decide)] at link
    unfold excluded at ex
    omega
  have remain9 : n%9 = 8 := by
    have ex := all 9 (by decide) (by decide)
    have link := Nat.mod_mod_of_dvd n (by decide : 3 ∣ 9)
    rw [small 3 (by decide) (by decide)] at link
    unfold excluded at ex
    omega
  have d5 := (last_residue (p := 5) (by decide)).mpr (small 5 (by decide) (by decide))
  have d7 := (last_residue (p := 7) (by decide)).mpr (small 7 (by decide) (by decide))
  have d8 := (last_residue (n := n) (p := 8) (by decide)).mpr remain8
  have d9 := (last_residue (n := n) (p := 9) (by decide)).mpr remain9
  exact Nat.lcm_dvd (Nat.lcm_dvd d5 d7) (Nat.lcm_dvd d8 d9)

theorem gap_iff : best n = none ↔ gap n := by
  rw [miss_all]
  constructor
  · exact fun all => ⟨reduce_gaps all,all 11 (by decide) (by decide),all 13 (by decide) (by decide)⟩
  · rintro ⟨divides,h11,h13⟩ p lo hi
    by_cases a : p = 11
    · subst p;exact h11
    by_cases b : p = 13
    · subst p;exact h13
    have checked : (List.range 15).all (fun k =>
        decide (3 ≤ k → k ≠ 11 → k ≠ 13 → k ∣ 2520)) = true := by decide +kernel
    have d : p ∣ 2520 :=
      of_decide_eq_true (List.all_eq_true.mp checked p (List.mem_range.mpr (by omega))) lo a b
    rw [(last_residue (by omega : 0 < p)).mp (Nat.dvd_trans d divides)]
    unfold excluded
    omega

theorem first_gap : best 5039 = none ∧ ∀ m < 5039, best m ≠ none := by
  refine ⟨gap_iff.mpr (by decide +kernel),?_⟩
  intro m lt miss
  have div := (gap_iff.mp miss).1
  obtain ⟨k,eq⟩ := div
  have : m = 2519 := by omega
  subst m
  exact (by decide +kernel : ¬gap 2519) (gap_iff.mp miss)

def misses := ((List.range 143).map (fun q => 2519+2520*q)).filter (fun m => decide (gap m))

theorem misses_size : misses.length = 60 := by decide +kernel

theorem misses_nodup : misses.Nodup := by decide +kernel

theorem gap_mod (n : Nat) : gap (n%360360) ↔ gap n := by
  have h (n : Nat) : 2520 ∣ n+1 ↔ n%2520 = 2519 :=
    last_residue (by decide)
  simp only [gap,h,Nat.mod_mod_of_dvd _ (by decide : 2520 ∣ 360360),
    Nat.mod_mod_of_dvd _ (by decide : 11 ∣ 360360),Nat.mod_mod_of_dvd _ (by decide : 13 ∣ 360360)]

theorem misses_iff : best n = none ↔ n%360360 ∈ misses := by
  rw [gap_iff,← gap_mod n,misses,List.mem_filter,decide_eq_true_eq]
  refine ⟨fun h => ⟨?_,h⟩,And.right⟩
  have eq := (last_residue (by decide : 0 < 2520)).mp h.1
  exact List.mem_map.mpr ⟨n%360360/2520,List.mem_range.mpr (by omega),by omega⟩

theorem misses_range {m : Nat} (ok : m ∈ misses) : 0 < m ∧ m < 360360 := by
  obtain ⟨q,mem,rfl⟩ := List.mem_map.mp (List.mem_filter.mp ok).1
  rw [List.mem_range] at mem
  omega

end RCompress.Brotli.Uniform.Tile
