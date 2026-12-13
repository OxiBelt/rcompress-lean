import RCompress.Cost.StrongBound

namespace RCompress.Brotli.Run.Dual

def startAt (l : Line) (goal : Nat) := (goal-1-l.intercept)/(l.slots-32)+1
def stopAt (l : Line) (goal : Nat) := (l.intercept-goal)/(32-l.slots)

variable {p j goal : Nat} {c : Curve} {l : Line}

theorem required (pos : 0 < goal) (possible : goal ≤ gain c j) (p : Nat) :
    goal+j*32 ≤ (tangent p c).value j := by
  unfold gain at possible
  have := (support c p).2 j
  omega

theorem rising (up : 32 < l.slots) (j : Nat) :
    l.value j = l.intercept+j*32+j*(l.slots-32) := by
  have eq := Nat.mul_add j 32 (l.slots-32)
  rw [Nat.add_sub_of_le (Nat.le_of_lt up)] at eq
  rw [Line.value,eq,Nat.add_assoc]

theorem falling (down : l.slots < 32) (j : Nat) :
    l.value j+j*(32-l.slots) = l.intercept+j*32 := by
  rw [Line.value,Nat.add_assoc,← Nat.mul_add,Nat.add_sub_of_le (Nat.le_of_lt down)]

theorem misses (failed : gain c p < goal) :
    (tangent p c).value p < goal+p*32 := by
  rw [(support c p).1];unfold gain at failed;omega

theorem right_cut (failed : gain c p < goal) (up : 32 < (tangent p c).slots) :
    p < startAt (tangent p c) goal ∧
    ∀ j, goal ≤ gain c j → startAt (tangent p c) goal ≤ j := by
  have width : 0 < (tangent p c).slots-32 := by omega
  have miss := misses failed
  rw [rising up] at miss
  constructor
  · rw [startAt,Nat.lt_succ_iff,Nat.le_div_iff_mul_le width]
    omega
  · intro j ok
    have keep := required (by omega) ok p
    rw [rising up] at keep
    change (goal-1-(tangent p c).intercept)/((tangent p c).slots-32) < j
    rw [Nat.div_lt_iff_lt_mul width]
    omega

theorem left_cut (failed : gain c p < goal) (down : (tangent p c).slots < 32)
    (base : goal ≤ (tangent p c).intercept) :
    stopAt (tangent p c) goal < p ∧
    ∀ j, goal ≤ gain c j → j ≤ stopAt (tangent p c) goal := by
  have width : 0 < 32-(tangent p c).slots := by omega
  have miss := misses failed
  have e := falling down p
  constructor
  · rw [stopAt,Nat.div_lt_iff_lt_mul width];omega
  · intro j ok
    have keep := required (by omega) ok p
    have := falling down j
    rw [stopAt,Nat.le_div_iff_mul_le width];omega

theorem impossible (down : (tangent p c).slots ≤ 32)
    (base : (tangent p c).intercept < goal) : ∀ j, gain c j < goal := by
  intro j
  have cost := Nat.mul_le_mul_left j down
  by_cases bad : gain c j < goal
  · exact bad
  have keep := required (by omega) (Nat.le_of_not_gt bad) p
  unfold Line.value at keep
  omega

end RCompress.Brotli.Run.Dual
