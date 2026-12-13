import RCompress.Cost.WeightOptimum

namespace RCompress.Zstd.FSE.Sparse

/-- Logical transition count for the suffix table. Every allowed tag,
    including one later rejected on mass, counts as an attempt. -/
def attempts (p : Bool) (d : Nat) : List Demand → Nat
  | [] => 0
  | e::es => attempts p d es + (solve p d es).length*(choices d e).length

theorem capacity (p : Bool) (d : Nat) (ev : List Demand) :
    (solve p d ev).length ≤ (policy p d).slots := by
  cases ev with
  | nil =>
    rw [solve,List.length_singleton]
    exact Nat.mul_pos (Nat.mul_pos (by decide : 0 < 4) (Nat.zero_lt_succ (2^d)))
      (by cases p <;> decide : 0 < stride p)
  | cons e es => exact Buckets.bound ..

theorem branching (d : Nat) (e : Demand) : (choices d e).length ≤ d+2 := by
  rw [choices]
  split <;> simp

theorem work (p : Bool) (d : Nat) (ev : List Demand) :
    attempts p d ev ≤ ev.length * ((policy p d).slots * (d+2)) := by
  induction ev with
  | nil => simp [attempts]
  | cons e es ih =>
    rw [attempts,List.length_cons,Nat.succ_mul]
    exact Nat.add_le_add ih (Nat.mul_le_mul (capacity ..) (branching ..))

theorem both (ws : List Nat) :
    attempts true 5 (wants ws) + attempts true 6 (wants ws) ≤ 288384 ∧
    attempts false 5 (wants ws) + attempts false 6 (wants ws) ≤ 36048 := by
  constructor
  · exact Nat.le_trans (Nat.add_le_add (work true 5 _) (work true 6 _))
      (by rw [wants_length];decide)
  · exact Nat.le_trans (Nat.add_le_add (work false 5 _) (work false 6 _))
      (by rw [wants_length];decide)

def aligned (h t a b : Nat) := (a+h)/8 + (b+t)/8

/-- Seven surplus bits cannot be rescued by any future alignments.
    Six can. These results concern independent alignment contexts. -/
theorem seven {a b c d : Nat} (h t : Nat) (gap : a+b+7 ≤ c+d) :
    aligned h t a b ≤ aligned h t c d := by
  unfold aligned;omega

theorem six : 8+0+6 = 7+7 ∧ aligned 0 0 8 0 > aligned 0 0 7 7 := by decide

/-- Eight equal-sum alternatives. Each is a unique minimum under
    some alignment pair. This does not assert simultaneous reachability
    in any particular Zstandard histogram. -/
theorem essential {i j : Nat} (lo : i < 8) (hi : j < 8) (ne : j ≠ i) :
    aligned (7-i) i i (7-i) < aligned (7-i) i j (7-j) := by
  unfold aligned;omega

end RCompress.Zstd.FSE.Sparse
