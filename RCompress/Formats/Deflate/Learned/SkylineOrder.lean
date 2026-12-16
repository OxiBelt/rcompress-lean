import RCompress.Formats.Deflate.Learned.LearnedAntichain

namespace RCompress.Deflate.Learned.Skyline
open LZ Wave Wave.Joint RCompress.Deflate.Dynamic
variable {b : Books} {w d e : Nat}

theorem monotone (one : Live b d) (two : Live b e)
    (rate : fee b d ≤ fee b e) (lane : min w d ≤ min w e) :
    key b w d ≤ key b w e := by
  have price := (Learned.compare one.has two.has).mpr rate
  by_cases small : e < w
  · have symbols : symbol d ≤ symbol e := Wire.Band.find_mono offsets (by omega)
    rw [key,ite_eq_left (show d < w by omega),key,ite_eq_left small]
    omega
  · have upper : key b w d ≤ nearSlots w := by
      by_cases short : d < w
      · exact Nat.le_of_lt (near one short)
      · rw [key,ite_eq_right short];exact Nat.min_le_right ..
    conv => rhs; rw [key,ite_eq_right small]
    exact Nat.le_min.mpr ⟨Nat.le_trans (Nat.min_le_left ..) price,upper⟩

theorem forward (one : Live b d) (two : Live b e) (lt : key b w d < key b w e) :
    Beats b w d e ↔ min w e ≤ min w d := by
  refine ⟨And.right,fun le => ⟨?_,le⟩⟩
  exact Nat.le_of_not_gt fun bad =>
    (Nat.not_le_of_gt lt) (monotone two one (Nat.le_of_lt bad) le)

theorem reverse (one : Live b d) (two : Live b e) (lt : key b w d < key b w e) :
    Beats b w e d ↔ fee b e ≤ fee b d := by
  refine ⟨And.left,fun le => ⟨le,?_⟩⟩
  exact Nat.le_of_not_gt fun bad =>
    (Nat.not_le_of_gt lt) (monotone two one le (Nat.le_of_lt bad))

theorem separate (one : Live b d) (two : Live b e) (lt : key b w d < key b w e) :
    (order b w).apart d e ↔ min w d < min w e ∧ fee b d < fee b e := by
  change (¬Beats b w d e ∧ ¬Beats b w e d) ↔ _
  rw [forward one two lt,reverse one two lt, Nat.not_le,Nat.not_le]

end RCompress.Deflate.Learned.Skyline
