import RCompress.Formats.Zstd.Catalogue.Allocation.PriceExchange

namespace RCompress.Zstd.Catalogue.Allocation
open Relabel

variable {weights offered chosen : List Nat} {price : Nat → Nat}

theorem orderedMinimum (high : weights.Pairwise (· ≥ ·))
    (cheap : offered.Pairwise (fun i j => price i ≤ price j))
    (distinct : chosen.Nodup) (admitted : chosen ⊆ offered)
    (count : chosen.length = weights.length) :
    invoice price weights offered ≤ invoice price weights chosen := by
  induction weights generalizing offered chosen with
  | nil => simp [invoice]
  | cons w ws ih =>
    cases chosen with
    | nil => simp at count
    | cons b bs =>
      cases offered with
      | nil => exact False.elim (List.not_mem_nil (admitted (List.mem_cons_self ..)))
      | cons a rest =>
        obtain ⟨le,tail⟩ := List.pairwise_cons.mp high
        obtain ⟨first,sorted⟩ := List.pairwise_cons.mp cheap
        have width : price a ≤ price b := by
          rcases List.mem_cons.mp (admitted (List.mem_cons_self ..)) with rfl|mem
          · exact Nat.le_refl _
          · exact first _ mem
        have best := ih tail sorted (noCollision distinct a)
          (inside distinct admitted) (by simpa using count)
        have change := moveLE (List.nodup_cons.mp distinct).2 le width
        rw [invoice,invoice]
        exact Nat.le_trans (Nat.add_le_add_left best _) change

theorem trim (weights slots : List Nat) (price : Nat → Nat) :
    invoice price weights (slots.take weights.length) = invoice price weights slots := by
  induction weights generalizing slots with
  | nil => simp [invoice]
  | cons x xs ih => cases slots <;> simp [invoice,ih]

end RCompress.Zstd.Catalogue.Allocation
