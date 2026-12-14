import RCompress.Prefix.SliceCode

namespace RCompress.PrefixCode.Threshold.Slice
open Enumerate

/-- Later rows store prefix prices through the *last child*, not
    past it. Obtain the full count by following just that last
    interval. The budget or population can force a unique tail. -/
def finish (f : Oracle) (j p b : Nat) : Nat → Nat
  | 0 => 1
  | r+1 =>
    let last := min b (2*p)
    if last = 0 then 1
    else f j b last + finish f (j+1) last (b-last) r

def Later (B start : Nat) (f : Oracle) :=
  ∀ j b x, start ≤ j → j ≤ 9 → Ready B j b x → f j b x = price (9-j) b x

variable {B start j b x p r : Nat} {f : Oracle}

theorem zero_budget (r p : Nat) : count r p 0 = 1 := by
  cases r with
  | zero => rfl
  | succ r => simp [count,prefixSum,zero_parent]

theorem finish_eq (ok : Later B start f) (depth : start ≤ j) (phase : r+j = 10)
    (live : Reach j (B-b) (2*p)) (budget : b ≤ B) :
    finish f j p b r = count r p b := by
  induction r generalizing j p b with
  | zero => rfl
  | succ r ih =>
    have child : Ready B j b (min b (2*p)) :=
      ⟨budget,Nat.min_le_left ..,down live (Nat.min_le_right ..)⟩
    simp only [finish]
    split
    next endEq =>
      by_cases empty : b = 0
      · subst b; exact (zero_budget ..).symm
      · rw [show p = 0 by omega,zero_parent]
    next =>
      rw [ok _ _ _ depth (by omega) child,show 9-j = r by omega,
        ih (by omega) (by omega) (descend child) (by omega),price,count,prefixSum]

theorem advance (ok : Later B (j+1) f) (early : j < 8) (cell : Ready B j b (x+1)) :
    price (9-j) b x + finish f (j+1) x (b-x) (9-j) = price (9-j) b (x+1) := by
  have prev : Ready B j b x := ⟨cell.1,by have := cell.2.1; omega,
    down cell.2.2 (Nat.le_succ _)⟩
  rw [finish_eq ok (Nat.le_refl _) (by omega) (descend prev) (by have := cell.1; omega)]
  rfl

end RCompress.PrefixCode.Threshold.Slice
