import RCompress.Formats.Brotli.Segmentation.TreePrefixes

namespace RCompress.Brotli.Segment

namespace Lane

structure Cost where
  merges : Nat
  digits : Nat
  stages : Nat
  deriving Repr, DecidableEq, BEq

/-- Give all independent merges at a level one stage and all
    independent odd-position digit reads one further stage. -/
def account : Nat → Nat → Cost
  | 0,_ => ⟨0,0,0⟩
  | h+1,n =>
    let prev := account h ((n+1)/2)
    ⟨prev.merges+(n-1)/2,prev.digits+n/2,
      prev.stages+(if n > 2 then 1 else 0)+(if n > 1 then 1 else 0)⟩

def ones (x : Nat) :=
  if x = 0 then 0 else ones (x/2)+x%2
termination_by x
decreasing_by omega

theorem bits (x : Nat) : ones x = ones (x/2)+x%2 := by
  by_cases e : x = 0
  · subst x;rfl
  · rw [ones,ite_eq_right e]

theorem positive {n : Nat} (pos : 1 < n) : 0 < height n := by
  rw [height,ite_eq_right (by omega)];omega

theorem half (n : Nat) (pos : 1 < n) : height n = height ((n+1)/2)+1 := by
  have one := positive pos
  have a := (height_iff n _).mp (Nat.le_refl _)
  have b := (height_iff ((n+1)/2) _).mp (Nat.le_refl _)
  have h : height n ≤ height ((n+1)/2)+1 := (height_iff ..).mpr (by
    rw [Nat.pow_succ];omega)
  have g : height ((n+1)/2) ≤ height n-1 := (height_iff ..).mpr (by
    have eq := Nat.pow_succ 2 (height n-1)
    rw [show (height n-1).succ = height n by omega] at eq
    omega)
  omega

theorem exactCost {n h : Nat} (fit : n ≤ 2^h) :
    (account h n).merges+ones (n-1) = n-1 ∧ (account h n).digits = n-1 ∧
    (account h n).stages = 2*height n-1 := by
  induction h generalizing n with
  | zero =>
    rw [Nat.pow_zero] at fit
    have e : n-1 = 0 := by omega
    simp [account,e,height,fit,ones]
  | succ h ih =>
    rw [Nat.pow_succ] at fit
    obtain ⟨m,d,s⟩ := ih (n := (n+1)/2) (by omega)
    rw [show (n+1)/2-1 = (n-1)/2 by omega] at m
    rw [account]
    dsimp only
    refine ⟨?_,by omega,?_⟩
    · rw [bits (n-1)];omega
    · by_cases small : n ≤ 1
      · have low : (n+1)/2 ≤ 1 := by omega
        simp [height,low] at s
        rw [height,ite_eq_left small]
        split <;> split <;> omega
      · rw [half n (by omega)]
        by_cases eq : n = 2
        · subst n
          simp [height] at s ⊢
          exact s
        · have := positive (n := (n+1)/2) (by omega)
          split <;> split <;> omega

theorem limit {n : Nat} (fits : n ≤ 31) :
    let c := account (height n) n
    c.merges ≤ 26 ∧ c.digits ≤ 30 ∧ c.stages ≤ 9 := by
  have all : ∀ i : Fin 32, let c := account (height i.val) i.val
    c.merges ≤ 26 ∧ c.digits ≤ 30 ∧ c.stages ≤ 9 := by decide +kernel
  exact all ⟨n,by omega⟩

end Lane

end RCompress.Brotli.Segment
