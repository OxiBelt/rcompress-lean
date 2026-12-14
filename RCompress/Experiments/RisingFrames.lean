import RCompress.Cost.RisingHeaders
import RCompress.Formats.Zstd.ArchiveGate

namespace RCompress.Zstd.Retarget.Archive.Rising

def run (last : Bool) (n : Nat) : Block := ⟨last,1,n,[0]⟩
def body (blocks last : Nat) := List.replicate blocks (run false 1024) ++ [run true (last+1)]
def wire (blocks last : Nat) := (body blocks last).flatMap Block.bytes
def size (blocks last : Nat) := 1024*blocks + last+1
def highest (blocks last : Nat) := if blocks = 0 then last+1 else 1024

variable {r n : Nat}

theorem shape (last : Bool) (le : n ≤ 1024) :
    Block.Shape 1024 (run last n) (run last n).bytes := by
  rw [Block.shape_iff]
  exact ⟨⟨by change 1 < 3; decide,le,rfl,by change 1 ≤ 1024; decide⟩,rfl⟩

theorem advance (n r : Nat) : body (n+1) r = run false 1024 :: body n r := by
  rw [body,List.replicate_succ,List.cons_append]; rfl

theorem size_step (n r : Nat) : size (n+1) r = 1024 + size n r := by
  unfold size; omega

theorem blocks (le : r < 1024) (n : Nat) :
    BlockStream 1024 (body n r) (wire n r) ∧
    (wire n r).length = 4*(n+1) ∧
    ∀ h, Decoded ⟨1024,[],.rfc⟩ noTracks h (body n r)
      (List.replicate (size n r) 0) noTracks := by
  have plain (last : Bool) (i : Nat) (small : i ≤ 1024) (h : Bytes) :
      Part ⟨1024,[],.rfc⟩ noTracks h (run last i) (List.replicate i 0) noTracks :=
    .raw (.rle ..) (by rw [List.length_replicate]; exact small)
  induction n with
  | zero =>
    have tag := BlockStream.last (shape true le) rfl
    have last := fun h => Decoded.cons (plain true (r+1) le h) (Decoded.nil noTracks _)
    refine ⟨by simpa [wire,body] using tag,?_,fun h => ?_⟩
    · simp [wire,body,Block.length,run]
    · simpa [size,body] using last h
  | succ n ih =>
    have data : wire (n+1) r = (run false 1024).bytes ++ wire n r := by
      rw [wire,advance,List.flatMap_cons]; rfl
    rw [data,advance]
    refine ⟨.more (shape false (Nat.le_refl _)) rfl ih.1,?_,?_⟩
    · rw [List.length_append,Block.length,ih.2.1]
      simp [run]; omega
    · intro h
      rw [size_step,← List.replicate_append_replicate]
      exact .cons (plain false 1024 (Nat.le_refl _) h) (ih.2.2 _)

theorem geometry (le : r < 1024) (n p : Nat) :
    Projection.analyze (Projection.view noTracks) p (body n r) =
      some ⟨.fixed (highest n r),size n r,Projection.view noTracks⟩ ∧
    Projection.width (body n r) = highest n r := by
  induction n generalizing p with
  | zero =>
    simp [body,Projection.analyze,Projection.one,Projection.add,Projection.width,
      Projection.outer,Block.extent,highest,size,run]
  | succ n ih =>
    obtain ⟨a,b⟩ := ih (p+1024)
    have small : highest n r ≤ 1024 := by unfold highest; split <;> omega
    rw [advance]
    simp only [Projection.analyze,Projection.width]
    simp [Projection.one,run,a,b,Projection.add,Projection.outer,Block.extent,size_step,
      Need.join,Need.fixed,show highest (n+1) r = 1024 by rfl,Nat.max_eq_left small]

end RCompress.Zstd.Retarget.Archive.Rising
