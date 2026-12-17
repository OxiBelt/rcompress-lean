import RCompress.Algorithms.StairDecode

namespace RCompress.Stair.Bands

def stride (t : Nat) := volume t 5
def starts (t : Nat) := 2227-77*t
def size (t : Nat) := starts t * stride t

def offset : Nat → Nat
  | 0 => 0
  | t+1 => offset t + size t

def select (v : Nat) : Nat → Nat
  | 0 => 0
  | t+1 => if v < offset (t+1) then select v t else t+1

variable {i j t v : Nat}

theorem mono (le : i ≤ j) : offset i ≤ offset j := by
  induction j with
  | zero => rw [show i = 0 by omega];exact Nat.le_refl _
  | succ j ih =>
    by_cases exact : i = j+1
    · rw [exact];exact Nat.le_refl _
    · rw [offset];have := ih (by omega);omega

theorem choose (cap : t ≤ j) (lo : offset t ≤ v) (hi : v < offset (t+1)) :
    select v j = t := by
  induction j with
  | zero => exact (Nat.eq_zero_of_le_zero cap).symm
  | succ j ih =>
    rw [select]
    by_cases last : t = j+1
    · subst t;rw [ite_eq_right (Nat.not_lt_of_le lo)]
    · have le : t+1 ≤ j+1 := by omega
      rw [ite_eq_left (Nat.lt_of_lt_of_le hi (mono le)),ih (by omega)]

theorem limits (j : Nat) (small : v < offset (j+1)) :
    select v j ≤ j ∧ offset (select v j) ≤ v ∧ v < offset (select v j+1) := by
  induction j with
  | zero => exact ⟨Nat.le_refl _,Nat.zero_le _,small⟩
  | succ j ih =>
    rw [select]
    split
    next down =>
      have := ih down
      exact ⟨Nat.le_trans this.1 (Nat.le_succ _),this.2⟩
    next up => exact ⟨Nat.le_refl _,by omega,small⟩

theorem last : offset 27 = 463064112 := by decide +kernel

end RCompress.Stair.Bands
