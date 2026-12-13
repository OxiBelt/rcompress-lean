import RCompress.Prefix.Kraft

namespace RCompress.PrefixCode

def leaves (ws : List Nat) (k : Nat) := (ws.filter (fun d => 0 < d ∧ d ≤ k)).length

def fringe (ws : List Nat) (k : Nat) := leaves ws k + (2^k - used ws k)

variable {ws : List Nat} {k d D : Nat}

theorem leaf_step (ws : List Nat) (k : Nat) :
    leaves ws (k+1) = leaves ws k + ws.count (k+1) := by
  induction ws with
  | nil => simp [leaves]
  | cons x ws ih =>
    simp only [leaves,List.filter_cons,List.count_cons] at ih ⊢
    simp only [decide_eq_true_eq,beq_iff_eq]
    split <;> split <;> split <;> (try simp only [List.length_cons]) <;> omega

theorem fringe_step (fit : Fits ws D) (limit : k+1 ≤ D) :
    fringe ws (k+1) = fringe ws k + (2^k-used ws k) := by
  have left := fit.level (show k ≤ D by omega)
  have right := fit.level limit
  rw [used,Nat.pow_succ] at right
  rw [fringe,fringe,leaf_step,used,Nat.pow_succ];omega

theorem unfilled (fit : Fits ws D) (member : d ∈ ws) (before : k < d) :
    used ws k < 2^k := by
  have upper := fit.level (fit.2 _ member)
  have le := before_next ws before
  have live := List.count_pos_iff.mpr member
  by_cases h : used ws k < 2^k
  · exact h
  have many := Nat.mul_le_mul_right (2^(d-k)) (Nat.le_of_not_gt h)
  rw [← Nat.pow_add,Nat.add_sub_of_le (Nat.le_of_lt before)] at many
  omega

theorem min_fringe (fit : Fits ws D) (member : d ∈ ws) (small : k ≤ d) :
    k+1 ≤ fringe ws k := by
  induction k with
  | zero => simp [fringe,used]
  | succ k ih =>
    have := unfilled fit member small
    rw [fringe_step fit (Nat.le_trans small (fit.2 _ member))]
    have := ih (by omega);omega

/-- A complete code with a depth-d leaf needs d+1 active leaves.
    Each level on the path contributes at least one new frontier node. -/
theorem leaf_bound (fit : Fits ws D) (full : used ws D = 2^D) (member : d ∈ ws) :
    d+1 ≤ leaves ws D := by
  have grow (j : Nat) (le : d ≤ j) (hi : j ≤ D) : fringe ws d ≤ fringe ws j := by
    induction j with
    | zero => rw [show d = 0 by omega];exact Nat.le_refl _
    | succ j ih =>
      by_cases eq : d = j+1
      · rw [eq];exact Nat.le_refl _
      rw [fringe_step fit hi];have := ih (by omega) (by omega);omega
  have low := Nat.le_trans (min_fringe fit member (Nat.le_refl _)) (grow D (fit.2 _ member) (Nat.le_refl _))
  simpa [fringe,full] using low

theorem depth_limit (fit : Fits ws D) (full : used ws D = 2^D) (member : d ∈ ws) :
    d < ws.length :=
  Nat.le_trans (leaf_bound fit full member) (List.length_filter_le ..)

end RCompress.PrefixCode
