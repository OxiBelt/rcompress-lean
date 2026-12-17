import RCompress.Algorithms.Reservation.RegretReduction

namespace RCompress.LZ.Reservation

namespace Regret

def onset (c : Curve) : List Nat → Nat
  | [] => 0
  | y::xs => max (y+xs.sum-c.amount (top xs+1)) (onset c xs)

variable {p : Budget} {v g : Nat} {xs : List Nat} {c : Curve}

theorem onsetIff (ord : Steps v xs) :
    onset c xs ≤ g ↔ ∀ n, 0 < n → n ≤ v → (atDemand n xs).writes ≤ c.amount n+g := by
  induction ord with
  | zero =>
    rw [onset]
    exact iff_of_true (Nat.zero_le _) (by intros;omega)
  | @more x y ys prior lt ih =>
    rw [onset,Nat.max_le,prior.last,ih]
    constructor
    · rintro ⟨cost,prev⟩ n pos le
      rw [atDemand,prior.last]
      split
      next early => exact prev n pos early
      next late =>
        have low := c.mono (show x+1 ≤ n by omega)
        dsimp only
        omega
    · intro all
      have atStep := all (x+1) (by omega) lt
      rw [issued prior (Nat.lt_succ_self x)] at atStep
      dsimp only at atStep
      refine ⟨by omega,?_⟩
      intro n pos hi
      have stepped := all n pos (by omega)
      rwa [atDemand,prior.last,ite_eq_left hi] at stepped

theorem value (ref : Faithful p v c) (ok : Valid p v xs) :
    onset c xs = loss p v xs := by
  have same (g : Nat) : onset c xs ≤ g ↔ loss p v xs ≤ g := by
    have eq := (threshold (xs := xs) (g := g) ref).symm.trans equivalent
    rw [and_iff_right ok,and_iff_right ok] at eq
    exact (onsetIff ok.1).trans eq.symm
  exact Nat.le_antisymm ((same _).mpr (Nat.le_refl _)) ((same _).mp (Nat.le_refl _))

def evaluate (c : Curve) : List Nat → Nat × Nat
  | [] => (0,0)
  | y::ys =>
    let (paid,peak) := evaluate c ys
    (y+paid,max (y+paid-c.amount (top ys+1)) peak)

theorem evaluates (c : Curve) (xs : List Nat) :
    evaluate c xs = (xs.sum,onset c xs) := by
  induction xs with
  | nil => rfl
  | cons y ys ih => rw [evaluate,ih,List.sum_cons,onset]

theorem exactCost (ref : Faithful p v c) (ok : Valid p v xs) :
    evaluate c xs = (xs.sum,loss p v xs) := by rw [evaluates,value ref ok]

end Regret

end RCompress.LZ.Reservation
