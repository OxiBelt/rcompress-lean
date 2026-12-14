import RCompress.Formats.Zstd.BlockPolicy
import RCompress.Formats.Zstd.LiteralCut

namespace RCompress.Zstd.Compact
open Seq.Count Literals.Short

/-- Fix the declared extent after changing only the two short prefixes. -/
def edit (p : Rule) (b : Block) (h : Literals.Header) (a r : Bytes) : Block :=
  let payload := Literals.Short.choose h++a++shrink p r
  {b with size := payload.length,payload := payload}

def patch (p : Rule) (b : Block) : Block :=
  if b.kind = 2 then
    match divide b.payload with
    | some (h,a,r) => edit p b h a r
    | none => b
  else b

variable {c : Context} {old new : Tracks} {h out : Bytes} {b : Block} {k : Nat}

theorem simulate (p : Rule) (c : Context) (old : Tracks) (h : Bytes) (k : Nat) (b : Block) :
    part c old h k (patch p b) = step p c old h k b := by
  rw [part,step,patch]
  by_cases coded : b.kind = 2
  · simp only [coded,↓reduceIte]
    cases found : divide b.payload with
    | none => simp [coded,miss found]
    | some pieces =>
      obtain ⟨head,a,r⟩ := pieces
      have made := replace found (shrink p r)
      simp only [edit,coded,↓reduceIte,transfer found,transfer made]
      split
      · cases Literals.decode old.tree head a with
        | none => rfl
        | some result =>
          obtain ⟨pool,book⟩ := result
          simp only [Option.map_some,Option.bind_eq_bind,Option.bind_some,preserve_section]
      · rfl
  · simp [coded]

theorem transfer_part {p : Rule} :
    Part c old h (patch p b) out new ↔ AllowsPart p c old h b out new := by
  have original := part_iff (c := c) (old := old) (h := h) (k := out.length)
    (b := patch p b) (out := out) (new := new)
  rw [simulate,step_iff] at original
  simpa using original.symm

theorem identical (c : Context) (old : Tracks) (h : Bytes) (k : Nat) (b : Block) :
    part c old h k (patch .firstByte b) = part c old h k b := by
  rw [simulate,agrees]

end RCompress.Zstd.Compact
