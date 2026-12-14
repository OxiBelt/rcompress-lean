import RCompress.Spec.AlignPlan
import RCompress.Formats.Deflate.SplicePack
import RCompress.Cost.SpliceBytes

namespace RCompress.Deflate.Splice.Align
open Wire LZ

/-- Each component is admitted with no external match source. -/
inductive Sources (r : Dynamic.Rule) (w : Nat) : List Chunk → Bytes → Prop where
  | empty : Sources r w [] []
  | cons {x xs a b} : x.data ≠ [] → Emits r w [] a x.data → Sources r w xs b →
      Sources r w (x::xs) (a++b)

variable {r : Dynamic.Rule} {mode : Permit} {p w : Nat} {xs : List Chunk}
    {out : List Piece} {v : Bill} {ys : Bytes}

theorem filler {f : List Piece} (ok : Parts r f []) (w : Nat) :
    Emits r w [] [] f := ⟨_,ok,.nil _⟩

theorem Plan.sound (path : Plan r mode p xs out v) (source : Sources r w xs ys) :
    Emits r w [] ys out ∧ (xs ≠ [] → out ≠ []) := by
  induction path generalizing ys with
  | finish valid _ =>
    cases source;exact ⟨filler valid _,by simp⟩
  | step first _ _ ih =>
    cases source with
    | cons live ok tail =>
      exact ⟨((filler first _).combine ok).combine (ih tail).1,by simp [live]⟩

theorem Plan.raw (path : Plan r mode 0 xs out v) (source : Sources r w xs ys) (live : xs ≠ []) :
    Stream r w [] ys (output out) ∧ (output out).length = ceiling v.finish := by
  obtain ⟨meaning,ne⟩ := path.sound source
  rw [written]
  refine ⟨meaning.stream (ne live),?_⟩
  rw [pack_length,← path.ending,endAt,ceiling,Nat.zero_add]

theorem form (old : Plan r free p xs out v) :
    ∃ ps u, Plan r compact p xs ps u ∧ u.noWorse v := by
  obtain ⟨_,_,plan,endSize,small,few⟩ := slide old (refl p 0)
  exact ⟨_,_,plan,endSize,small,few⟩

theorem preserves (old : Plan r free 0 xs out v) (source : Sources r w xs ys) (live : xs ≠ []) :
    ∃ ps u, Plan r compact 0 xs ps u ∧ u.noWorse v ∧
      Stream r w [] ys (output ps) ∧ (output ps).length ≤ (output out).length := by
  obtain ⟨_,_,plan,price⟩ := form old
  obtain ⟨stream,bytes⟩ := plan.raw source live
  refine ⟨_,_,plan,price,stream,?_⟩
  rw [bytes,(old.raw source live).2];have := price.1;unfold ceiling;omega

end RCompress.Deflate.Splice.Align
