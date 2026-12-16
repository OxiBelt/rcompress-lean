import RCompress.Formats.Zstd.Templates.Schedule.SpacedOptimum

namespace RCompress.Zstd.Templates.Schedule
open Huffman

namespace Adverse

theorem partition (h k : Nat) : divide (h+1) (input h k) = batches h k := by
  induction k with
  | zero => simp [input,batches,divide]
  | succ k ih =>
    have next : batches h (k+1) = row h :: batches h k := List.replicate_succ
    have append : input h (k+1) = row h ++ input h k := by rw [input,next,List.flatten_cons];rfl
    have ne : input h (k+1) ≠ [] := by
      apply List.ne_nil_of_length_pos
      rw [append,List.length_append,rowLen];omega
    rw [divide,ite_eq_right ne,append,Nat.max_eq_left (by omega),next]
    have take : (row h ++ input h k).take (h+1) = row h := by rw [←rowLen h];exact List.take_left
    have drop : (row h ++ input h k).drop (h+1) = input h k := by rw [←rowLen h];exact List.drop_left
    rw [take,drop,ih]

theorem fixedCuts {xs : List Bytes} (ok : ∀ x ∈ xs, x.length = 38) (ne : xs ≠ []) :
    (xs.flatten.length = xs.length*38) ∧ cuts 38 xs.flatten (xs.length-1) = xs := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    obtain ⟨sz,tail⟩ := List.forall_mem_cons.mp ok
    by_cases e : xs = []
    · subst xs;simp [cuts,sz]
    have pos := List.length_pos_iff.mpr e
    obtain ⟨len,eq⟩ := ih tail e
    have take : (x++xs.flatten).take 38 = x := by rw [←sz];exact List.take_left
    have drop : (x++xs.flatten).drop 38 = xs.flatten := by rw [←sz];exact List.drop_left
    rw [List.flatten_cons,List.length_append,sz,len,List.length_cons,Nat.add_sub_cancel]
    refine ⟨by omega,?_⟩
    conv => lhs; arg 3; rw [show xs.length = xs.length-1+1 by omega]
    rw [cuts,take,drop,eq]

theorem sharp (h k : Nat) :
    let xs := (input h (k+1)).flatten
    (buffered (h+1) 38 xs).length = (encode 38 xs).length + 14*k := by
  have all : ∀ x ∈ input h (k+1), x.length = 38 := by
    intro x hit
    obtain ⟨a,inside,m⟩ := List.mem_flatten.mp hit
    obtain ⟨_,rfl⟩ := List.mem_replicate.mp inside
    exact equalSizes m
  have ne : input h (k+1) ≠ [] := by
    rw [input,batches,List.replicate_succ,List.flatten_cons]
    apply List.ne_nil_of_length_pos
    rw [List.length_append,rowLen];omega
  obtain ⟨len,eq⟩ := fixedCuts all ne
  have same : pieces 38 (input h (k+1)).flatten = input h (k+1) := by
    rw [pieces,show Group.width 38 = 38 by rfl,Group.turns,len]
    rw [show ((input h (k+1)).length*38-1)/38 = (input h (k+1)).length-1 by omega]
    exact eq
  have ok : Fits (input h (k+1)) := fun x m => by rw [all x m];decide
  dsimp only
  rw [buffered,encode,same,(framed _ ok ne .rfc).2,forecast ok,partition,saturation]
  exact (Nat.add_assoc ..).symm

end Adverse

end RCompress.Zstd.Templates.Schedule
