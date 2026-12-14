import RCompress.Cost.GainFront

namespace RCompress.Marginal

theorem higher {low high : Nat} (le : low ≤ high) (xs : List Nat) :
    above high xs ≤ above low xs := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    simp only [above,List.countP_cons,decide_eq_true_eq] at ih ⊢
    split <;> split <;> omega

variable {xs ys : List Nat}

theorem sharp (ok : Domain xs) {k t : Nat} (valid : Valid t k xs) :
    optimum xs k = dual t k xs := by
  obtain ⟨sub,size,_,price,_⟩ := solved valid
  exact Nat.le_antisymm (upper (attainable ok _) _)
    ((optimal ok k).2.2.2 _ ⟨_,sub,size,price⟩)

/-- Locate the exact k-th marginal price without selecting any
    positions. Equivalent to a cumulative count probe. -/
theorem slope (ok : Domain xs) (k t : Nat) :
    optimum xs k + t < optimum xs (k+1) ↔ k < above t xs := by
  constructor
  · intro inc
    by_cases room : k < above t xs
    · exact room
    by_cases eq : k = above t xs
    · rw [eq,atThreshold ok] at inc
      have top := (minimum ok (above t xs+1)).2 t
      unfold dual at inc top
      rw [Nat.mul_succ] at top
      omega
    have cap := (threshold ok k).1
    let x := ((train xs).cut k).fee
    have bound : x ≤ t := by
      by_cases less : x ≤ t
      · exact less
      have big := higher (show t ≤ x-1 by omega) xs
      rw [equal,show x-1+1 = x by omega] at big
      have live : Valid x k xs := cap
      have := live.2 (by omega)
      omega
    have price := (minimum ok k).1
    have upper := (minimum ok (k+1)).2 x
    change optimum xs k = dual x k xs at price
    unfold dual at price upper
    rw [Nat.mul_succ] at upper
    omega
  · intro live
    let x := ((train xs).cut (k+1)).fee
    have current : Valid x (k+1) xs := (threshold ok _).1
    by_cases big : t < x
    · have old := (minimum ok k).2 x
      have new := sharp ok current
      unfold dual at old new
      rw [Nat.mul_succ] at new
      omega
    · have le := higher (show x ≤ t by omega) xs
      have n : above t xs = k+1 := by have := current.1;omega
      have next : Valid (t+1) (k+1) xs := by
        have := equal xs t
        unfold Valid;omega
      have old := (minimum ok k).2 (t+1)
      have new := sharp ok next
      unfold dual at old new
      rw [Nat.mul_succ (t+1) k] at new
      omega

theorem capped {n : Nat} (a : Domain xs) (b : Domain ys)
    (same : ∀ k ≤ n, optimum xs k = optimum ys k) (t : Nat) :
    min n (above t xs) = min n (above t ys) := by
  have compare (k : Nat) (lt : k < n) : k < above t xs ↔ k < above t ys := by
    rw [← slope a k,← slope b k,same k (by omega),same (k+1) lt]
  rcases Nat.lt_trichotomy (min n (above t xs)) (min n (above t ys)) with l|e|r
  · have := compare (above t xs) (by omega);omega
  · exact e
  · have := compare (above t ys) (by omega);omega

end RCompress.Marginal
