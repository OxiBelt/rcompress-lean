import RCompress.Formats.Brotli.Snapshots.BoundedSupport

namespace RCompress.Brotli.Snapshots
open Segment Segment.Lane

namespace Palette

theorem overflow {left : Nat} {book vs : List UInt64} (ok : book.Nodup)
    (failed : gather left book vs = none) :
    ∃ ws : List UInt64, ws.Nodup ∧ ws.length = book.length+left+1 ∧
      ∀ y ∈ ws, y ∈ book ∨ y ∈ vs := by
  induction vs generalizing left book with
  | nil => contradiction
  | cons x xs ih =>
    rw [gather] at failed
    split at failed
    next _ =>
      obtain ⟨ws,nd,len,sub⟩ := ih ok failed
      exact ⟨ws,nd,len,fun y h => (sub y h).imp_right (List.mem_cons_of_mem x)⟩
    next fresh =>
      have nd := List.nodup_cons.mpr ⟨fresh,ok⟩
      split at failed
      next stop =>
        refine ⟨x::book,nd,by simp [stop],?_⟩
        intro y h
        rcases List.mem_cons.mp h with rfl|mem
        · exact .inr List.mem_cons_self
        · exact .inl mem
      next active =>
        obtain ⟨ws,unique,len,sub⟩ := ih nd failed
        rw [List.length_cons] at len
        refine ⟨ws,unique,by omega,?_⟩
        intro y h
        have := sub y h
        rw [List.mem_cons] at this ⊢
        grind

theorem failure (cap : Nat) (vs : List UInt64) :
    limited cap vs = none ↔ cap < (support vs).length := by
  constructor
  · intro h
    obtain ⟨ws,nd,len,sub⟩ := overflow (List.nodup_nil (α := UInt64)) h
    have small : ws ⊆ support vs := fun y mem =>
      coverage vs ((sub y mem).resolve_left (List.not_mem_nil))
    have le := nd.length_le_of_subset small
    simp only [List.length_nil] at len
    omega
  · intro large
    cases h : limited cap vs with
    | none => rfl
    | some b =>
      have small := (bounded h).2
      rw [sizeEq (bounded h).1] at small
      omega

theorem fits (cap : Nat) (vs : List UInt64) :
    (∃ book, limited cap vs = some book) ↔ (support vs).length ≤ cap := by
  have h := failure cap vs
  cases eq : limited cap vs with
  | none =>
    have lt := h.mp eq
    simp [Nat.not_le.mpr lt]
  | some book =>
    have le := (bounded eq).2
    rw [sizeEq (bounded eq).1] at le
    simp [le]

end Palette

end RCompress.Brotli.Snapshots
