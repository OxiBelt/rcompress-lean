import Init

namespace RCompress.PrefixCode.Threshold.Slice

/-- j decisions have spent s internal nodes. Is it possible to offer
    at least x children now, ignoring the remaining budget? -/
inductive Reach : Nat → Nat → Nat → Prop where
  | root {x} : x ≤ 2 → Reach 0 0 x
  | step {j s p x} : Reach j s p → x ≤ 2*p → Reach (j+1) (s+p) x

def least : Nat → Nat → Nat
  | 0,_ => 0
  | j+1,x => (x+1)/2 + least j ((x+1)/2)

def peak (j : Nat) := 2^(j+1) - 2

variable {j s x y p : Nat}

theorem lower (j : Nat) (le : x ≤ y) : least j x ≤ least j y := by
  induction j generalizing x y with
  | zero => exact Nat.le_refl _
  | succ j ih =>
    rw [least,least]
    exact Nat.add_le_add (by omega) (ih (by omega))

theorem max_step (j : Nat) : peak (j+1) = peak j + 2^(j+1) := by
  have pos := Nat.two_pow_pos j
  unfold peak
  rw [Nat.pow_succ _ (j+1),Nat.pow_succ _ j]
  omega

theorem full (le : x ≤ 2^(j+1)) : Reach j (peak j) x := by
  induction j generalizing x with
  | zero => exact .root le
  | succ j ih =>
    rw [max_step]
    rw [Nat.pow_succ] at le
    exact .step (ih (Nat.le_refl _)) (by omega)

theorem bounds (ok : Reach j s x) :
    x ≤ 2^(j+1) ∧ least j x ≤ s ∧ s ≤ peak j := by
  induction ok with
  | root le => exact ⟨le,Nat.zero_le _,Nat.zero_le _⟩
  | @step j s p x _ cap ih =>
    have := lower (x := (x+1)/2) (y := p) j (by omega)
    rw [Nat.pow_succ _ (j+1),max_step,least]
    omega

theorem characterize :
    Reach j s x ↔ x ≤ 2^(j+1) ∧ least j x ≤ s ∧ s ≤ peak j := by
  refine ⟨bounds,?_⟩
  induction j generalizing s x with
  | zero =>
    rintro ⟨le,_,hi⟩
    rw [show peak 0 = 0 by rfl] at hi
    rw [show s = 0 by omega]
    exact .root le
  | succ j ih =>
    rintro ⟨le,lo,hi⟩
    rw [Nat.pow_succ] at le
    rw [least] at lo
    rw [max_step] at hi
    by_cases first : s ≤ peak j + (x+1)/2
    · let p := (x+1)/2
      have ok : Reach j (s-p) p := ih ⟨by unfold p; omega,by unfold p; omega,by unfold p; omega⟩
      have step := Reach.step (x := x) ok (by unfold p; omega)
      rwa [Nat.sub_add_cancel (by unfold p; omega : p ≤ s)] at step
    · have ok := full (j := j) (x := s-peak j) (by omega)
      have step := Reach.step (x := x) ok (by omega)
      rwa [Nat.add_sub_of_le (by omega : peak j ≤ s)] at step

end RCompress.PrefixCode.Threshold.Slice
