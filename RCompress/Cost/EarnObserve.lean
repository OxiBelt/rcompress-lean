import RCompress.Algorithms.EarnCode
import RCompress.Core.Numbering

namespace RCompress.Deflate.Splice.EditBudget
open Wire

def result (p v : Nat) := (debit (entry p 3 v),saved (entry p 3 v))

theorem flips : ∀ j : Fin 7,
    (2 ^^^ (2^j.val) : Nat) < 128 ∧ result 1 (2 ^^^ (2^j.val)) ≠ result 1 2 :=
  by decide +kernel

/-- Even a certificate particular to the value two must inspect
    all seven individual bits to imply the exact joint result. -/
theorem sensitive (read : List Nat)
    (certain : ∀ x : Nat, x < 128 → (∀ i ∈ read, x.testBit i = Nat.testBit 2 i) →
      result 1 x = result 1 2) :
    7 ≤ read.length := by
  have all : List.range 7 ⊆ read := by
    intro i mem
    obtain ⟨lo,no⟩ := flips ⟨i,List.mem_range.mp mem⟩
    apply Classical.byContradiction
    intro absent
    apply no
    apply certain _ lo
    intro j seen
    have diff : i ≠ j := by intro eq;subst j;contradiction
    simp [Nat.testBit_xor,diff]
  simpa using List.nodup_range.length_le_of_subset all

def source : Fin 8 → Nat × Nat
  | ⟨0,_⟩ => (1,1)
  | ⟨1,_⟩ => (4,4)
  | ⟨2,_⟩ => (2,4)
  | ⟨3,_⟩ => (1,4)
  | ⟨4,_⟩ => (6,0)
  | ⟨5,_⟩ => (4,0)
  | ⟨6,_⟩ => (1,2)
  | _ => (0,0)

theorem valid : ∀ i : Fin 8, (source i).2 < 2^padding (source i).1 ∧
    entry (source i).1 3 (source i).2 = i.val := by decide +kernel

theorem separate : ∀ i j : Fin 8, result (source i).1 (source i).2 =
    result (source j).1 (source j).2 → i = j := by decide +kernel

theorem information (encode : Nat → Nat → Nat) (decode : Nat → Nat × Nat) (cap : Nat)
    (limit : ∀ p v, v < 2^padding p → encode p v < cap)
    (correct : ∀ p v, v < 2^padding p → decode (encode p v) = result p v) :
    8 ≤ cap := by
  refine (Numbering.numbers 8 (by decide)).minimum (fun i => encode (source i).1 (source i).2)
    ?_ cap (fun i => limit _ _ (valid i).1)
  intro i j eq
  apply separate
  rw [← correct _ _ (valid i).1,← correct _ _ (valid j).1,eq]

end RCompress.Deflate.Splice.EditBudget
