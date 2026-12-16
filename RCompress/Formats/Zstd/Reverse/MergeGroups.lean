import RCompress.Formats.Zstd.Reverse.MergeBinding
import RCompress.Formats.Zstd.Reverse.MergePrepend
import RCompress.Formats.Zstd.Reverse.AnchorPayload

namespace RCompress.Zstd.Backward.Fuse
open LZ RCompress.Zstd.Seq Anchor

theorem repeated (r : Repeats) (d : Nat) :
    least (Zstd.move r d) ⟨0,d⟩ = 1 ∧ Zstd.move (Zstd.move r d) d = Zstd.move r d := by
  have key := (Anchor.first r d).symm
  refine ⟨?_,?_⟩
  · simp only [least,Anchor.first,ite_true]
  · exact ite_eq_left key

variable {r : Repeats} {ts us : List Token} {h v : Bytes} {l : Nat}

theorem Coalesces.entropy (merge : Coalesces ts us)
    (ok : Expands Group.limits h ts v) (small : l+v.length ≤ 131072) :
    Reduces (Anchor.groups r l us) (Anchor.groups r l ts) := by
  induction merge generalizing r h v l with
  | nil => exact Reduces.same (usable r ok small)
  | push t _ ih =>
    have good := usable r ok small
    obtain ⟨a,b,head,tail,rfl⟩ := expands_cons.mp ok
    rw [List.length_append,head.size] at small
    cases t with
    | lit =>
      rw [Anchor.groups,Anchor.groups]
      simp only [Token.size] at small
      exact ih tail (by omega)
    | copy d n =>
      rw [Anchor.groups,Anchor.groups]
      exact (ih (l := 0) (r := Zstd.move r d) tail (by omega)).cons (good _ List.mem_cons_self)
  | @join ts us d x y action ih =>
    have good := usable r ok small
    obtain ⟨a,b,head,tail,rfl⟩ := expands_cons.mp ok
    rw [List.length_append,head.size] at small
    simp only [Token.size] at small
    have more := action.expands tail (show b.length ≤ 131072 by omega)
    obtain ⟨c,e,second,_,eq⟩ := expands_cons.mp more
    rw [eq,List.length_append,second.size] at small
    simp only [Token.size] at small
    have result := (ih (r := Zstd.move r d) (l := 0) tail
      (by rw [eq,List.length_append,second.size];simp only [Token.size];omega)).cons
      (q := ⟨l,least r ⟨l,d⟩,x⟩) (good _ List.mem_cons_self)
    rw [Anchor.groups,(repeated r d).1,(repeated r d).2] at result
    have ready := List.forall_mem_cons.mp (List.forall_mem_cons.mp result.left).2
    rw [Anchor.groups,Anchor.groups]
    exact (combine (List.forall_mem_cons.mp result.left).1 second.1.2.2.1
      (by omega) ready.2).trans result

end RCompress.Zstd.Backward.Fuse
