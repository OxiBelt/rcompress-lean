import RCompress.Formats.Shared.Search.Share.RisingCredit

namespace RCompress.Shared.Search.Share
open Brotli Brotli.Scalars

namespace Pricing

def demanded (w : Nat) (xs : List RowLoad) (k : Nat) := w < surplus w xs k

instance (w : Nat) (xs : List RowLoad) (k : Nat) : Decidable (demanded w xs k) := by
  unfold demanded;infer_instance

theorem included (w k : Nat) {xs : List RowLoad} {a : RowLoad} (h : a ∈ xs) :
    amount w k a ≤ surplus w xs k := by
  unfold surplus
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    rw [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp h with rfl|tail
    · exact Nat.le_add_right ..
    · exact Nat.le_trans (ih tail) (Nat.le_add_left ..)

theorem onlyReturn {w k r : Nat} {xs : List RowLoad}
    (several : 2 ≤ k) (later : k ≤ r) (off : ¬ demanded w xs k) (onAgain : demanded w xs r) :
    w = 2 ∧ k = 2 ∧ surplus w xs k = w ∧ RowLoad.mk 1 1 ∈ xs ∧
    ∀ j, 2 < j → demanded w xs j := by
  unfold demanded at *
  obtain ⟨a,mem,le,rise⟩ := oneRose (by omega : surplus w xs k < surplus w xs r)
  obtain ⟨width,rfl,tie,cost⟩ := limited later several (by omega) rise
  refine ⟨width,tie,by omega,mem,?_⟩
  intro j after
  have cap := included w j mem
  subst w
  simp only [amount,advantage] at cap
  omega

def alternating : List RowLoad := [⟨1,1⟩,⟨3,9⟩]

theorem exactGap (k : Nat) : demanded 2 alternating k ↔ k = 1 ∨ 3 ≤ k := by
  simp only [demanded,alternating,surplus,List.map_cons,List.map_nil,
    List.sum_cons,List.sum_nil,amount,advantage]
  omega

theorem strictLoss (k : Nat) (offAt : 2 ≤ k) (xs : List RowLoad) (w : Nat)
    (strict : surplus w xs k < w) : ∀ r ≥ k, ¬ demanded w xs r := by
  intro r le yes
  have eq := (onlyReturn offAt le (fun h => Nat.not_lt_of_ge (Nat.le_of_lt strict) h)
    yes).2.2.1
  omega

end Pricing

end RCompress.Shared.Search.Share
