import RCompress.Formats.Zstd.Templates.Schedule.PacketPlans

namespace RCompress.Zstd.Templates.Schedule
open Huffman

/-- A non-positive horizon is clipped to one. Empty *chunks* are
    legal. An empty batch would not communicate a last bit. -/
def divide (h : Nat) (chunks : List Bytes) : Batches :=
  if chunks = [] then [] else
    chunks.take (max h 1) :: divide h (chunks.drop (max h 1))
termination_by chunks.length
decreasing_by
  rw [List.length_drop]
  have : 0 < chunks.length := List.length_pos_iff.mpr (by assumption)
  omega

theorem division (h : Nat) (chunks : List Bytes) :
    (divide h chunks).flatten = chunks ∧ Ready (divide h chunks) ∧
    (∀ p ∈ divide h chunks, p.length ≤ max h 1) ∧
    (divide h chunks).length * max h 1 < chunks.length + max h 1 := by
  rw [divide]
  split
  next e => subst chunks;simp [Ready];omega
  next nonempty =>
    have pos := List.length_pos_iff.mpr nonempty
    obtain ⟨eq,ready,lim,sharp⟩ := division h (chunks.drop (max h 1))
    have live : chunks.take (max h 1) ≠ [] := List.ne_nil_of_length_pos (by rw [List.length_take];omega)
    refine ⟨by rw [List.flatten_cons,eq,List.take_append_drop],
      List.forall_mem_cons.mpr ⟨live,ready⟩,List.forall_mem_cons.mpr
        ⟨by rw [List.length_take];omega,lim⟩,?_⟩
    rw [List.length_cons,Nat.succ_mul]
    rw [List.length_drop] at sharp
    by_cases short : chunks.length ≤ max h 1
    · rw [List.drop_eq_nil_of_le short,show divide h [] = [] by rw [divide];simp]
      simp;omega
    · omega
termination_by chunks.length
decreasing_by rw [List.length_drop];omega

theorem countLimit (h : Nat) {chunks : List Bytes} (nonempty : chunks ≠ []) :
    (divide h chunks).length-1 ≤ (chunks.length-1)/max h 1 := by
  obtain ⟨_,_,_,high⟩ := division h chunks
  have pos := List.length_pos_iff.mpr nonempty
  apply (Nat.le_div_iff_mul_le (by omega : 0 < max h 1)).mpr
  rw [Nat.sub_mul,Nat.one_mul]
  omega

end RCompress.Zstd.Templates.Schedule
