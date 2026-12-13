import RCompress.Cost.StreamStorage

namespace RCompress.Zstd.Expansion
open Wire

variable {p : Policy} {xs out : Bytes}

theorem room {w : Nat} {c : Context} {s t : Tracks} {h : Bytes} {b : Block}
    (shape : Block.Shape w b xs) (made : Part c s h b out t) :
    out.length ≤ 131072*(xs.length/4) := by
  have cap := Incremental.partBound made
  have need : 0 < out.length → 0 < b.payload.length := by
    intro nonempty
    cases made with
    | raw plain _ =>
      cases plain with
      | raw => exact nonempty
      | rle => exact Nat.zero_lt_succ _
    | coded _ eq lit _ _ _ =>
      cases lit with
      | block h _ _ =>
        have length := Literals.BitsSpec.bound h
        rw [unpack_length] at length
        rw [eq,List.length_append,List.length_append];omega
  rw [(Block.shape_iff.mp shape).2,Block.length];omega

theorem payload {w : Nat} {c : Context} {s t : Tracks} {h : Bytes} {bs : List Block}
    (shape : BlockStream w bs xs) (made : Decoded c s h bs out t) :
    out.length ≤ 131072*(xs.length/4) := by
  induction shape generalizing s h out with
  | last shape last =>
    cases made with
    | cons act next =>
      cases next
      rw [List.append_nil];exact room shape act
  | more head last _ ih =>
    cases made with
    | cons act more =>
      have first := room head act
      have tail := ih more
      rw [List.length_append,List.length_append];omega

theorem frame {f : Frame} (shape : FrameSpec f xs) (made : FrameOutput p f out) :
    out.length ≤ 131072*((xs.length-6)/4) := by
  cases shape with
  | skip => cases made;exact Nat.zero_le _
  | standard tag blocks _ =>
    obtain ⟨r,_,_,rfl⟩ := header_shape.mp tag
    cases made with
    | standard _ _ run _ _ =>
      have head := r.size_range
      have use := payload blocks run
      rw [List.length_append,List.length_append];omega

theorem series {fs : List Frame} (shape : Series fs xs) (made : Joined (FrameOutput p) fs out) :
    out.length ≤ 131072*((xs.length-6)/4) := by
  induction shape generalizing out with
  | empty => cases made;exact Nat.zero_le _
  | cons head _ ih =>
    cases made with
    | cons act more =>
      have size := head.progress
      have first := frame head act
      have tail := ih more
      rw [List.length_append,List.length_append];omega

theorem bound (ok : Stream p xs out) : out.length ≤ 131072*((xs.length-6)/4) := by
  obtain ⟨_,_,wire,run⟩ := ok
  exact series wire run

end RCompress.Zstd.Expansion
