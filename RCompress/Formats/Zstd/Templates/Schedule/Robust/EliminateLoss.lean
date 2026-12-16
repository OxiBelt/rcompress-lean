import RCompress.Formats.Zstd.Templates.Schedule.Robust.GuaranteedTie

namespace RCompress.Zstd.Templates.Schedule
open Huffman

namespace Robust

open Adverse

theorem eliminates (h k b : Nat) :
    let xs := (input h (k+1)).flatten
    (Robust.encode b (h+1) 38 xs).length = (Schedule.encode 38 xs).length ∧
    (Robust.encode b (h+1) 38 xs).length+14*k = (buffered (h+1) 38 xs).length := by
  have all : ∀ x ∈ input h (k+1), x.length = 38 := by
    intro x hit
    obtain ⟨a,inside,m⟩ := List.mem_flatten.mp hit
    obtain ⟨_,rfl⟩ := List.mem_replicate.mp inside
    exact equalSizes m
  have ne : input h (k+1) ≠ [] := by
    rw [input,Adverse.batches,List.replicate_succ,List.flatten_cons]
    apply List.ne_nil_of_length_pos
    rw [List.length_append,rowLen];omega
  obtain ⟨len,eq⟩ := fixedCuts all ne
  have same : pieces 38 (input h (k+1)).flatten = input h (k+1) := by
    rw [pieces,show Group.width 38 = 38 by rfl,Group.turns,len]
    rw [show ((input h (k+1)).length*38-1)/38 = (input h (k+1)).length-1 by omega]
    exact eq
  have zero : (stream b none (Robust.batches (h+1) 38 (input h (k+1)).flatten)).risk = 0 := by
    rw [Robust.batches,same,partition]
    exact noRisk (.inl rfl) h (k+1) b
  obtain ⟨low,hi,_⟩ := comparison b (h+1) 38 (input h (k+1)).flatten
  have prior := sharp h k
  dsimp only at prior ⊢
  omega

end Robust

end RCompress.Zstd.Templates.Schedule
