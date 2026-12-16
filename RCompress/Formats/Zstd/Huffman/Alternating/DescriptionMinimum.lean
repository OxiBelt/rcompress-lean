import RCompress.Formats.Zstd.Huffman.Alternating.DuoMinimum

import RCompress.Formats.Zstd.FSE.SparseConverse
import RCompress.Cost.SparseMinimum

namespace RCompress.Zstd.Huffman.Alternating
open Wire FSE

/-- The class fixes only the normalized distribution and accuracy.
    The count grammar, terminal pair and unused bits remain free. -/
def Form (d : Description) (ws : List Nat) (raw : Bytes) :=
  ∃ head body, DescriptionSpec 6 12 d head ∧
    DuoPayload (build d.log d.weights) ws body ∧
    (head ++ body).length < 128 ∧
    raw = little 1 (head++body).length ++ (head++body)

variable {d : Description} {ws : List Nat} {raw : Bytes}

theorem Form.toWeights (h : Form d ws raw) : WeightSpec ws raw := by
  obtain ⟨_,_,header,payload,fit,rfl⟩ := h
  exact .compressed fit (leField_iff.mpr ⟨by omega,rfl⟩) rfl header payload

theorem emitted (valid : d.Valid 6 12) (len : ws.length ≤ 255)
    (h : compressedWeights d ws = some raw) : Form d ws raw := by
  obtain ⟨body,hit,rest⟩ := Option.bind_eq_some_iff.mp h
  dsimp only at rest
  split at rest
  next small =>
    cases rest
    exact ⟨_,body,valid.emits,writeDuo_spec (build_size ..) len hit,small,rfl⟩
  next => contradiction

theorem repair (h : Form d ws raw) :
    ∃ best, compressedWeights d ws = some best ∧ Form d ws best ∧ best.length ≤ raw.length := by
  obtain ⟨head,other,header,payload,fit,rfl⟩ := h
  have live : ∀ x ∈ ws, (build d.log d.weights).Layout x := by
    obtain ⟨_,_,_,_,_,_,_,_,dual,_⟩ := payload
    have valid := header.valid
    have used := Sparse.observed (d := d.log) (by have := valid.1;omega)
      valid.2.2.2.2.2 dual
    exact fun x hx => description_layout header (used x hx)
  obtain ⟨data,hit⟩ := existsDuo payload live (build_size ..)
  have le := (shortest payload live hit).1
  have hd := Sparse.smallest header
  have small : (d.bytes++data).length ≤ (head++other).length := by
    rw [List.length_append,List.length_append];omega
  have eq : compressedWeights d ws =
      some (little 1 (d.bytes++data).length ++ (d.bytes++data)) := by
    simp only [compressedWeights,hit,Option.bind_eq_bind,Option.bind_some,
      ite_eq_left (Nat.lt_of_le_of_lt small fit)]
  refine ⟨_,eq,emitted header.valid payload.1 eq,?_⟩
  simp only [List.length_append,little_length] at small ⊢
  omega

end RCompress.Zstd.Huffman.Alternating
