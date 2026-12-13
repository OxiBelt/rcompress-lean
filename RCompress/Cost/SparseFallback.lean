import RCompress.Cost.SparsePrice
import RCompress.Formats.Zstd.Huffman.BankWire

namespace RCompress.Zstd.FSE.Sparse
open Huffman PrefixCode Wire

variable {ws ls : List Nat}

theorem allActive {ev : List Demand} {d : Nat}
    (equal : ls.length = ev.length) (ok : ∀ k ∈ ls, 0 < k ∧ k ≤ d) :
    Admissible d ev ls := by
  induction ls generalizing ev with
  | nil =>
    obtain rfl := List.length_eq_zero_iff.mp equal.symm
    exact .empty
  | cons k ks ih =>
    cases ev with
    | nil => simp at equal
    | cons e es =>
      obtain ⟨head,tail⟩ := List.forall_mem_cons.mp ok
      exact .live head.1 (Nat.le_succ_of_le head.2) (ih (by simpa using equal) tail)

theorem embed (ok : Dyadic.Full ls) :
    distribution 5 ls = Dyadic.distribution ls ∧ widths 5 ls = ls := by
  constructor
  · apply List.map_congr_left
    intro k m
    have := ok.active _ m
    simp [count,show k ≠ 0 by omega,show k ≠ 5+1 by omega]
  · have eq : ∀ k ∈ ls, min 5 k = id k :=
      fun k h => Nat.min_eq_right (ok.active _ h).2
    rw [widths,List.map_congr_left eq,List.map_id]

theorem fallback (ws : List Nat) (ok : Dyadic.Full ls) : Feasible 5 (wants ws) ls := by
  refine ⟨allActive (ok.size.trans (wants_length ws).symm) ok.active,?_⟩
  rw [mass,(embed ok).1,Dyadic.distribution,List.map_map]
  simp only [Function.comp_def,Int.ofNat_eq_natCast,Int.natAbs_natCast]
  exact (PM.occupancy ok.active).symm.trans ok.filled

theorem encodedPrice (ok : Dyadic.Full ls) (live : ∀ i ∈ ws, i < 12) :
    bytes 5 (wants ws) ls = Dyadic.size ls ws := by
  have same : describe 5 ls = Dyadic.describe ls := by
    rw [describe,Dyadic.describe,(embed ok).1]
  rw [bytes,← header (fallback ws ok),same,amount _ live,(embed ok).2]
  rfl

/-- The original witness portfolio remains available on the larger
    alphabet of normalized counts. -/
theorem existsRow (precise : Bool) (live : ∀ i ∈ ws, i < 12) (short : ws.length ≤ 255) :
    ∃ a, train precise 5 (wants ws) = some a ∧ a.price 5 ≤ 125 := by
  obtain ⟨a,hit,bound⟩ := train_optimum precise (fallback ws (Dyadic.bank_ok ws))
  rw [encodedPrice (Dyadic.bank_ok ws) live] at bound
  have := Dyadic.bank_size live short
  exact ⟨a,hit,by cases precise <;> simp at bound <;> omega⟩

theorem existsTree {widths : List Nat} {d : Nat} (precise : Bool) (ok : Complete ws widths d) :
    ∃ a, train precise 5 (wants ws) = some a ∧ a.price 5 ≤ if precise then 107 else 108 := by
  obtain ⟨a,hit,bound⟩ := train_optimum precise (fallback ws (Dyadic.small_ok ws).1)
  rw [encodedPrice (Dyadic.small_ok ws).1 (Dyadic.mass_limit ok).1] at bound
  have := Dyadic.tree_payload ok
  exact ⟨a,hit,by cases precise <;> simp at bound ⊢ <;> omega⟩

end RCompress.Zstd.FSE.Sparse
