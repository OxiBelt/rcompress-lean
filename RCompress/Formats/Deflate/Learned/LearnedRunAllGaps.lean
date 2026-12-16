import RCompress.Formats.Deflate.Learned.LearnedRunAllWidths

namespace RCompress.Deflate.Learned.Run
open LZ Wave Wave.Joint

variable {f : Bool} {w k : Nat}

theorem literal_floor (f : Bool) (wide : 0 < w) :
    floor f w 0 = (size f+w-1)/w := by
  have pos : 1 ≤ (size f+w-1)/w := by
    apply Nat.le_div_iff_mul_le wide |>.mpr
    unfold size
    omega
  have small : lead f ≤ 1 := by cases f <;> decide
  simp only [floor,Nat.mul_zero,Nat.zero_mul,Nat.add_zero]
  exact Nat.max_eq_right (by omega)

theorem copy_floor (f : Bool) (wide : 0 < w) :
    floor f w 7 = size f := by
  have live := exists_score f wide (k := 7) (by decide)
  have cap := (issue_bounds live).1
  have len : (atWidth f w).source.length = size f := List.length_replicate
  rw [len] at cap
  change floor f w 7 ≤ size f at cap
  have low : lead f + 10*7 ≤ floor f w 7 := Nat.le_max_left ..
  exact Nat.le_antisymm cap (by unfold size;omega)

theorem tight (f : Bool) (two : 2 ≤ w) :
    let slow := score f w 7
    let fast := score f w 0
    Project.Minimal (possible f w) slow ∧
    Project.Minimal (possible f w) fast ∧
    Project.Minimal (physicalBytes f w) (roundPrice fast) ∧
    WinsAfter slow fast ∧
    slow.2-fast.2 = size f - (size f+w-1)/w := by
  have wide : 0 < w := by omega
  dsimp only
  rw [all_widths two,all_widths two,bytes wide]
  refine ⟨⟨7,by decide,rfl⟩,⟨0,by decide,rfl⟩,?_,?_,?_⟩
  · exact Prod.ext (byte_size wide (exists_score f wide (k := 0) (by decide))) rfl
  · exact ⟨show 225 < 232 by decide,show 232-225 ≤ 7 by decide,
      show (232+7)/8 = (225+7)/8 by decide,growing f two (show 0 < 7 by decide)⟩
  · simp only [score,copy_floor f wide,literal_floor f wide]

theorem maximum (f : Bool) (wide : 0 < w) {p q : Price} (a : possible f w p)
    (b : possible f w q) : p.2-q.2 ≤ (score f w 7).2 - (score f w 0).2 := by
  simp only [score,copy_floor f wide,literal_floor f wide]
  have len : (atWidth f w).source.length = size f := List.length_replicate
  have le := issue_gap wide a b
  rwa [len] at le

end RCompress.Deflate.Learned.Run
