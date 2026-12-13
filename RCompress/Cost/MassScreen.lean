import RCompress.Algorithms.SparseStep

namespace RCompress.Zstd.FSE.Sparse.Frontier

def ones (n : Nat) : Nat :=
  if n = 0 then 0 else n%2 + ones (n/2)
termination_by n
decreasing_by omega

theorem half (n : Nat) : ones n = n%2 + ones (n/2) := by
  by_cases empty : n = 0
  · subst n;simp
  · rw [ones,ite_eq_right empty]

theorem addOne (n : Nat) : ones (n+1) ≤ ones n + 1 := by
  rw [half (n+1),half n]
  by_cases odd : n%2 = 1
  · rw [show (n+1)/2 = n/2+1 by omega]
    have := addOne (n/2)
    omega
  rw [show (n+1)/2 = n/2 by omega];omega
termination_by n
decreasing_by omega

theorem addPower (k n : Nat) : ones (n+2^k) ≤ ones n + 1 := by
  induction k generalizing n with
  | zero => exact addOne _
  | succ k ih =>
    rw [half (n+2^(k+1)),half n,Nat.pow_succ,
      show (n+2^k*2)/2 = n/2+2^k by omega]
    have := ih (n/2);omega

/-- If there are r positions still to the left, u of them mandatory,
    can the missing mass fit? Each live tag contributes one power of two. -/
def viable (d r u m : Nat) :=
  m ≤ 2^d ∧ u ≤ 2^d-m ∧ 2^d-m ≤ r*2^(d-1) ∧ ones (2^d-m) ≤ r

instance (d r u m : Nat) : Decidable (viable d r u m) := by unfold viable;infer_instance

variable {d r u k : Nat} {e : Demand} {x : Label}

theorem full (d : Nat) : viable d 0 0 (2^d) := by simp [viable,ones]

theorem earlier (allowedTag : k ∈ choices d e)
    (room : viable d r u (extend d e x k).total) :
    viable d (r+1) (u+e.required.toNat) x.total := by
  obtain ⟨bound,off⟩ := allowed.mp allowedTag
  by_cases zero : k = 0
  · have eq : (extend d e x k).total = x.total := by rw [extend,ite_eq_left zero];split <;> rfl
    rw [eq] at room
    simp only [viable,Nat.succ_mul,off zero,Bool.toNat_false] at *
    have := Nat.two_pow_pos (d-1)
    omega
  · have price := (tagged (by omega : 0 < k) bound).2.2
    have smaller : 2^(d-min d k) ≤ 2^(d-1) := Nat.pow_le_pow_right (by decide) (by omega)
    have used := Nat.two_pow_pos (d-min d k)
    have need : e.required.toNat ≤ 1 := by cases e.required <;> decide
    rw [extend,ite_eq_right zero] at room
    simp only [viable,price] at room
    have gap : 2^d-x.total = 2^d - (2^(d-min d k)+x.total) + 2^(d-min d k) := by omega
    rw [viable,gap,Nat.succ_mul]
    have := addPower (d-min d k) (2^d - (2^(d-min d k)+x.total))
    omega

end RCompress.Zstd.FSE.Sparse.Frontier
