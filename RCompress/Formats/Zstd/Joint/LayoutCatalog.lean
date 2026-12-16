import RCompress.Formats.Zstd.Joint.GroupSpace

namespace RCompress.Zstd.Joined.Stored.Compact.Layout

/-- Simultaneous lower bound and exact cutoff for equal-width groups. -/
def check (w : Nat) :=
  decide (1055327391012 ≤ total w ∧ (total w ≤ 2^40 ↔ w ≤ 134))

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 30000 in
theorem band : (List.range' 1 4096).all check = true := by decide +kernel

theorem too_wide {w : Nat} (big : 4096 < w) : 2^40 < total w := by
  have le : 6 ≤ groups w := by
    have := Nat.zero_le (4095/w)
    unfold groups; omega
  apply Nat.lt_of_lt_of_le _ (monotone w le)
  rw [start]
  have vol : (bounds w 5).volume = 555761664*w := by
    simp [Fields.volume,bounds,floorCount,quota]
    omega
  rw [vol]
  omega

theorem cutoff {w : Nat} (pos : 0 < w) :
    1055327391012 ≤ total w ∧ (total w ≤ 2^40 ↔ w ≤ 134) := by
  by_cases big : 4096 < w
  · have := too_wide big;omega
  have hit : w ∈ List.range' 1 4096 :=
    List.mem_range'.mpr ⟨w-1,by omega,by omega⟩
  exact of_decide_eq_true (List.all_eq_true.mp band w hit)

theorem fewest {w : Nat} (pos : 0 < w) (fit : total w ≤ 2^40) :
    36 ≤ groups w := by
  have le := (cutoff pos).2.mp fit
  have floor : 30 ≤ 4095/w := (Nat.le_div_iff_mul_le pos).mpr (by omega)
  unfold groups
  omega

theorem controls :
    groups 133 = 36 ∧ total 133 ≤ 2^40 ∧
    groups 134 = 36 ∧ total 134 ≤ 2^40 ∧ 2^40 < total 135 := by
  decide +kernel

end RCompress.Zstd.Joined.Stored.Compact.Layout
