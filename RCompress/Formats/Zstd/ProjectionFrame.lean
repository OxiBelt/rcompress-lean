import RCompress.Formats.Zstd.ProjectionWire

namespace RCompress.Zstd.Compact
open Seq.Count

def emit (p : Rule) (f : Frame) (xs : Bytes) : Bytes :=
  match f with
  | .skip .. => Retarget.Archive.keep f xs
  | .standard _ bs cs => original xs ++ body (bs.map (patch p)) ++ trailer cs

def changed : Frame → Nat
  | .standard _ bs _ => (bs.filter (·.kind == 2)).length
  | .skip .. => 0

theorem delta (p : Rule) (bs : List Block) :
    (body (bs.map (patch p))).length ≤ (body bs).length ∧
      (body bs).length ≤ (body (bs.map (patch p))).length+
        3*(bs.filter (·.kind == 2)).length := by
  induction bs with
  | nil => exact ⟨Nat.zero_le _,Nat.zero_le _⟩
  | cons b bs ih =>
    have first := charge p b
    rw [List.map_cons,show body (patch p b :: bs.map (patch p)) =
      (patch p b).bytes++body (bs.map (patch p)) from rfl,
      show body (b::bs) = b.bytes++body bs from rfl,List.length_append,List.length_append,
      List.filter_cons]
    split
    next => rw [List.length_cons];omega
    next ne =>
      have eq : patch p b = b := by simp [patch,show b.kind ≠ 2 by simpa using ne]
      rw [eq];omega

variable {f : Frame} {xs : Bytes}

theorem frame (p : Rule) (ok : FrameSpec f xs) (tail : Bytes) :
    FrameSpec (lower p f) (emit p f (xs++tail)) ∧
    (emit p f (xs++tail)).length ≤ xs.length ∧
    xs.length ≤ (emit p f (xs++tail)).length+3*changed f := by
  cases ok with
  | skip lo hi tag len =>
    have keep := FrameSpec.skip lo hi tag len
    rw [emit,Retarget.Archive.keep_skip keep]
    exact ⟨keep,Nat.le_refl _,Nat.le_add_right ..⟩
  | @standard h bs cs head data tr prefixOk blocks trailerOk =>
    have pre : original (head++data++tr++tail) = head := by
      simp only [List.append_assoc,original_eq prefixOk]
    rw [emit,pre,end_field trailerOk]
    refine ⟨.standard prefixOk (carry p blocks) trailerOk,?_⟩
    have lengths := delta p bs
    rw [stream_shape blocks,changed]
    simp only [List.length_append];omega

end RCompress.Zstd.Compact
