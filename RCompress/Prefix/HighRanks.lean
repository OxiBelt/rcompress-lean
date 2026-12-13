import RCompress.Prefix.ByteNumerals

namespace RCompress.PrefixCode.Numerals

/-- Number of prefixes consumed by the current width or longer ones. -/
def capacity (ls : List Nat) (k : Nat) := base .longerFirst ls k + ls.count k

theorem small (ls : List Nat) (b : Nat) :
    let occupied := used ls b
    let large := deep ls (b+1)
    (ls.length ≤ large → occupied = 0) ∧
    (ls.length ≤ large + 1 → 2*occupied = 2^b ∨ 4*occupied ≤ 2^b) ∧
    (ls.length ≤ large + 2 → occupied = 2^b ∨ 4*occupied ≤ 3*2^b) := by
  induction ls with
  | nil =>
    have zero : used [] b = 0 := by induction b <;> simp [used, *]
    simp [zero]
  | cons k ls ih =>
    have quarter (two : 2 ≤ k) (cap : k ≤ b) : 4*2^(b-k) ≤ 2^b := by
      have le := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2+(b-k) ≤ b)
      rw [Nat.pow_add] at le
      exact le
    have half (one : k = 1) (cap : k ≤ b) : 2*2^(b-k) = 2^b := by
      rw [show 2*2^(b-k) = 2^(1+(b-k)) by rw [Nat.pow_add],show 1+(b-k) = b by omega]
    have count : deep ls (b+1) ≤ ls.length := List.countP_le_length
    dsimp only at ih ⊢
    simp only [deep,List.countP_cons,List.length_cons,decide_eq_true_eq,PM.contribution] at *
    by_cases more : b+1 ≤ k
    · rw [ite_eq_left more,ite_eq_right (by omega : ¬(0 < k ∧ k ≤ b))]
      omega
    · rw [ite_eq_right more]
      split
      next use =>
        have : 2*2^(b-k) = 2^b ∨ 4*2^(b-k) ≤ 2^b := by
          by_cases eq : k = 1
          · exact .inl (half eq use.2)
          · exact .inr (quarter (by omega) use.2)
        omega
      next => omega

variable {ls : List Nat} {d k i : Nat}

theorem caps (ok : Fits ls d) (filled : used ls d = 2^d) (len : ls.length ≤ 256)
    (le : k+1 ≤ d) :
    capacity ls (k+1) ≤ 256 ∧
    (8 ≤ k → capacity ls (k+1) ≤ 254) ∧
    (9 ≤ k → capacity ls (k+1) ≤ 252) := by
  let t := capacity ls (k+1)
  have size : t ≤ deep ls (k+1) := by
    have := population ok filled le
    unfold t capacity
    rw [partition];omega
  have high : deep ls (k+1) ≤ 256 := Nat.le_trans List.countP_le_length len
  have before := ok.level le
  rw [used,Nat.pow_succ] at before
  have eq : t = 2*(2^k - used ls k) := by
    simp only [t,capacity,base,used,Nat.pow_succ]
    omega
  have at9 : 8 ≤ k → t ≤ 254 := by
    intro lo
    have huge := Nat.pow_le_pow_right (by decide : 0 < 2) lo
    have := (small ls k).1;omega
  have at10 : 9 ≤ k → t ≤ 252 := by
    intro lo
    have huge := Nat.pow_le_pow_right (by decide : 0 < 2) lo
    have := (small ls k).2.2;omega
  exact ⟨Nat.le_trans size high,at9,at10⟩

end RCompress.PrefixCode.Numerals
