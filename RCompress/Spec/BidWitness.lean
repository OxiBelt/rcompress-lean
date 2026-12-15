import RCompress.Prefix.FirstPrice

namespace RCompress.PrefixCode.Bid
open Dual

inductive Witness (b p : Nat) : List Nat → List Nat → Prop
  | nil : Witness b p [] []
  | step {f d fs ds} : Stable b p (2^b*f) d → Witness b p fs ds →
      Witness b p (f::fs) (d::ds)

variable {b p : Nat} {xs ls ks : List Nat}

theorem Witness.shape (ok : Witness b p xs ls) :
    ls.length = xs.length ∧ ∀ d ∈ ls, 0 < d ∧ d ≤ b := by
  induction ok with
  | nil => simp
  | step first _ ih =>
    exact ⟨by simp [ih.1],List.forall_mem_cons.mpr ⟨⟨first.1,first.2.1⟩,ih.2⟩⟩

theorem Witness.lower (ok : Witness b p xs ls) (same : ks.length = xs.length)
    (live : ∀ d ∈ ks, 0 < d ∧ d ≤ b) :
    2^b*PM.pathCost xs ls + p*PM.area b ls ≤
      2^b*PM.pathCost xs ks + p*PM.area b ks := by
  induction ok generalizing ks with
  | nil =>
    have empty : ks = [] := List.length_eq_zero_iff.mp same
    rw [empty];exact Nat.le_refl _
  | @step f d fs ds stable _ ih =>
    cases ks with
    | nil => contradiction
    | cons y ys =>
      obtain ⟨range,other⟩ := List.forall_mem_cons.mp live
      have tail := ih (Nat.succ.inj same) other
      have one := minimum stable range.1 range.2
      simp only [PM.path_cons,PM.area_cons,Nat.mul_add]
      simp only [tax,slots,Nat.mul_assoc] at one
      omega

theorem aligned (depth : 0 < b) (valid : Positive xs) (p : Nat) :
    Witness b p xs (vector b p xs) := by
  induction xs with
  | nil => exact .nil
  | cons f fs ih =>
    obtain ⟨live,more⟩ := List.forall_mem_cons.mp valid
    exact .step (stable depth live (Nat.le_refl _) (Nat.le_succ _)) (ih more)

end RCompress.PrefixCode.Bid
