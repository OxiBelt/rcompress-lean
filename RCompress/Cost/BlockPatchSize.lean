import RCompress.Formats.Zstd.BlockPatch

namespace RCompress.Zstd.Compact
open Seq.Count Literals.Short

variable {p : Rule} {b : Block} {w : Nat}

theorem layout (p : Rule) (b : Block) :
    (patch p b).last = b.last ∧ (patch p b).kind = b.kind := by
  rw [patch]
  split
  · split <;> exact ⟨rfl,rfl⟩
  · exact ⟨rfl,rfl⟩

theorem charge (p : Rule) (b : Block) :
    (patch p b).bytes.length ≤ b.bytes.length ∧
      b.bytes.length ≤ (patch p b).bytes.length+3 := by
  rw [Block.length,Block.length,patch]
  split
  · split
    next h a r hit =>
      obtain ⟨_,_,hdr,eq⟩ := divide_iff.mp hit
      have cost := least hdr
      have fee := Seq.Count.length p r
      simp only [edit,eq,List.length_append]
      omega
    next => omega
  · omega

theorem shape (p : Rule) (ok : Block.Valid w b) : Block.Valid w (patch p b) := by
  have le := (charge p b).1
  rw [Block.length,Block.length] at le
  rw [patch] at le ⊢
  split
  next coded =>
    split
    next h a r found =>
      have cap := ok.2.2.2
      simp only [coded,↓reduceIte,found,edit] at le
      have small := Nat.le_trans (Nat.le_of_add_le_add_left le) cap
      exact ⟨by change b.kind < 3;omega,small,by simp [edit,Block.extent,coded],small⟩
    next => exact ok
  next => exact ok

end RCompress.Zstd.Compact
