import RCompress.Algorithms.Checkpoint.OffsetPlan

namespace RCompress.LZ.Checkpoint
open Credit

variable {a b : Nat} {p : Limits} {h x : Bytes} {ts : List Token}

theorem portionLE (t : Token) (le : a ≤ b) : (region b t).length ≤ (region a t).length := by
  cases t with
  | lit => exact Nat.le_refl 0
  | copy => simp only [region,List.length_range'];omega

theorem workLE (w : Nat) (ts : List Token) (le : a ≤ b) :
    (effort w ts b).1 ≤ (effort w ts a).1 ∧ (effort w ts b).2 ≤ (effort w ts a).2 := by
  induction ts generalizing a b with
  | nil => exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  | cons t ts ih =>
    have prev := ih (Nat.add_le_add_right le t.size)
    have head := portionLE t le
    rw [effort,effort]
    split <;> split <;> simp only <;> omega

theorem displacementBound (ok : Expands p h ts x) (k : Nat) :
    (effort p.window ts k).1 ≤ min (effort p.window ts 0).1 (p.window-k) ∧
    (effort p.window ts k).2 ≤ min (effort p.window ts 0).2 (p.window-k) := by
  have a := budget ok k
  have b := workLE p.window ts (Nat.zero_le k)
  omega

theorem charged (ok : Expands p h ts x) {r : Nat} (cap : r ≤ p.window) :
    let k := live h.length r ts
    k + (effort p.window ts k).2 ≤ p.window ∧
    (effort p.window ts k).1 ≤ min ts.length (p.window-k) := by
  intro k
  have fits : k ≤ p.window := by unfold k live residual;omega
  have e := budget ok k
  exact ⟨by omega,e.1⟩

end RCompress.LZ.Checkpoint
