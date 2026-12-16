import RCompress.Formats.Zstd.Huffman.Reduction.MaximumHeader

namespace RCompress.Zstd.Huffman.Reduction
open Wire FSE Alternating

def lower (a : Pairs.Origin) (x : UInt8) : Pairs.Origin :=
  ⟨max a.val (x.toNat-15),by have := x.toNat_lt;omega⟩

def earliest (xs : Bytes) := xs.foldl lower 0

theorem extrema (xs : Bytes) (a : Pairs.Origin) (y : Nat) :
    (xs.foldl lower a).val ≤ y ↔ a.val ≤ y ∧ ∀ x ∈ xs, x.toNat < y+16 := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons,ih,List.forall_mem_cons]
    simp only [lower]
    rw [← and_assoc]
    exact and_congr (by omega) Iff.rfl

theorem below {a : Pairs.Origin} {xs : Bytes} (h : Pairs.Valid a xs) :
    (earliest xs).val ≤ a.val ∧ Pairs.Valid (earliest xs) xs := by
  have le : (earliest xs).val ≤ a.val :=
    (extrema xs 0 a.val).mpr ⟨Nat.zero_le _,fun x mem => (h x mem).2⟩
  refine ⟨le,?_⟩
  intro x mem
  have side : (earliest xs).val ≤ x.toNat := Nat.le_trans le (h _ mem).1
  have hi := ((extrema xs 0 (earliest xs).val).mp (Nat.le_refl _)).2 x mem
  exact ⟨side,hi⟩

def accept (xs : Bytes) : Bool :=
  let candidate := earliest xs
  xs.all (fun x => decide (candidate.val ≤ x.toNat))

theorem accepts (xs : Bytes) : accept xs ↔ ∃ a, Pairs.Valid a xs := by
  simp only [accept,List.all_eq_true,decide_eq_true_eq]
  constructor
  · intro ok
    exact ⟨earliest xs,fun x mem =>
      ⟨ok _ mem,((extrema xs 0 _).mp (Nat.le_refl _)).2 x mem⟩⟩
  · rintro ⟨_,h⟩ x mem
    exact ((below h).2 _ mem).1

theorem earliestPrice {a : Pairs.Origin} {xs raw : Bytes} (h : Pairs.Valid a xs)
    (wire : BookSpec (Pairs.book a) raw) : (header (earliest xs)).length ≤ raw.length := by
  rw [(winnerVector _).2.1]
  exact Nat.le_trans (monotone (below h).1) ((winnerVector a).2.2.2 _ wire)

end RCompress.Zstd.Huffman.Reduction
