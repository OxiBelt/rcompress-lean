import RCompress.Formats.Deflate.Learned.LearnedRunMinimum

namespace RCompress.Deflate.Learned.Run
open LZ Wave Wave.Joint

variable {w k j : Nat}

theorem single (f : Bool) (le : k ≤ 7) : floor f 1 k = size f := by
  simp only [floor,show 1-1 = 0 by decide,Nat.mul_zero,Nat.add_zero,Nat.add_sub_cancel,Nat.div_one]
  unfold size
  omega

theorem growth (f : Bool) (two : 2 ≤ w) (k : Nat) :
    floor f w k+4 ≤ floor f w (k+1) := by
  let n := floor f w (k+1)
  have wide : 0 < w := by omega
  have ok : Fits f w (k+1) n := (floor_iff wide).mp (Nat.le_refl _)
  obtain ⟨seed,lanes⟩ := ok
  rw [Nat.succ_mul k] at lanes
  have enough : Fits f w k (n-4) := by
    refine ⟨by omega,?_⟩
    rw [Nat.sub_mul]
    omega
  have less := (floor_iff wide).mpr enough
  change floor f w k+4 ≤ n
  omega

theorem strict (f : Bool) (two : 2 ≤ w) (k : Nat) :
    floor f w k < floor f w (k+1) := by
  have := growth f two k
  omega

theorem upper (f : Bool) (wide : 0 < w) (k : Nat) :
    floor f w (k+1) ≤ floor f w k+10 := by
  have ok : Fits f w k (floor f w k) := (floor_iff wide).mp (Nat.le_refl _)
  obtain ⟨seed,lanes⟩ := ok
  rw [floor_iff wide,Fits,Nat.succ_mul k,Nat.add_mul]
  omega

theorem growing (f : Bool) (two : 2 ≤ w) (lt : j < k) :
    floor f w j < floor f w k := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases same : j = k
    · subst j;exact strict f two k
    · exact Nat.lt_trans (ih (by omega)) (strict f two _)

theorem endpoints_growth :
    floor false 2 2 = floor false 2 1+4 ∧
    floor false 70 2 = floor false 70 1+10 := by decide +kernel

def score (f : Bool) (w k : Nat) : Price := (232-k,floor f w k)

theorem unique (f : Bool) (two : 2 ≤ w) (left : j ≤ 7) (right : k ≤ 7)
    (le : Under (score f w j) (score f w k)) : j = k := by
  have low : 232-j ≤ 232-k := le.1
  have high : floor f w j ≤ floor f w k := le.2
  by_cases lt : k < j
  · exact (Nat.not_lt_of_ge high (growing f two lt)).elim
  · omega

end RCompress.Deflate.Learned.Run
