import RCompress.Formats.Zstd.Reverse.MergeSaving

namespace RCompress.Zstd.Backward.Fuse
open RCompress.Zstd.Quotient RCompress.Zstd.Seq FSE

variable {xs ys ps : List Sequence} {q : Sequence}

theorem Reduces.cons (ok : Reduces xs ys) (legal : Defaultable q) :
    Reduces (q::xs) (q::ys) := by
  refine ⟨List.forall_mem_cons.mpr ⟨legal,ok.left⟩,List.forall_mem_cons.mpr ⟨legal,ok.right⟩,
    by simp,Nat.succ_le_succ ok.length,?_⟩
  have bound := ok.bound
  by_cases e : xs = []
  · have f := ok.nil.mp e
    subst xs;subst ys
    simp [credit,gap,penalty]
  have ne : ys ≠ [] := mt ok.nil.mpr e
  have pre := (step_bound (state ok.left) (state ok.right) legal).2.2
  simp only [credit,head,advance,pay,List.isEmpty_iff,e,ne,ite_false,List.length_cons,
    Nat.succ_sub_succ_eq_sub] at bound ⊢
  omega

theorem Reduces.append (ok : Reduces xs ys) (pre : Ready ps) :
    Reduces (ps++xs) (ps++ys) := by
  induction ps with
  | nil => exact ok
  | cons q ps ih =>
    obtain ⟨valid,tail⟩ := List.forall_mem_cons.mp pre
    exact (ih tail).cons valid

theorem Reduces.saved (ok : Reduces xs ys) :
    sectionSize (tally xs) + (ys.length-xs.length) + (ys.length-xs.length)/8 +
      (amount ys.length - amount xs.length) ≤ sectionSize (tally ys) := by
  by_cases e : xs = []
  · rw [ok.nil.mp e,e];simp
  have ne : ys ≠ [] := mt ok.nil.mpr e
  have bits := ok.bound
  unfold credit at bits
  have le := ok.length
  have size : amount xs.length ≤ amount ys.length := by
    unfold amount
    repeat' first | omega | split
  simp only [sectionSize,count_eq,List.length_eq_zero_iff,e,ne,ite_false]
  omega

theorem Reduces.strict (ok : Reduces xs ys) (short : xs.length < ys.length) :
    sectionSize (tally xs) < sectionSize (tally ys) := by
  have := ok.saved
  omega

end RCompress.Zstd.Backward.Fuse
