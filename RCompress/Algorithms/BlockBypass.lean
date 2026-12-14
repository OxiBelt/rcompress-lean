import RCompress.Cost.BlockForecast

namespace RCompress.Zstd.Compact
open Seq.Count Literals.Short

variable {p : Rule} {b : Block} {w : Nat}

theorem unmodified (ok : Block.Valid w b) (eq : (patch p b).bytes.length = b.bytes.length) :
    patch p b = b := by
  rw [Block.length,Block.length,patch] at eq
  rw [patch]
  split
  next kind =>
    cases found : divide b.payload with
    | none => rfl
    | some pieces =>
      obtain ⟨head,a,r⟩ := pieces
      obtain ⟨_,hdr,correct,payload⟩ := divide_iff.mp found
      obtain ⟨legal,le,_⟩ := least correct
      have short := (Seq.Count.length p r).1
      simp only [kind,↓reduceIte,found,edit] at eq
      simp only [payload,List.length_append] at eq
      have wire : Literals.Short.choose head = hdr := unique_width legal correct (by omega)
      have same : shrink p r = r := no_change (by omega)
      have len := ok.2.2.1
      rw [Block.extent,kind,ite_eq_right (by decide)] at len
      simp only [edit,wire,same,← payload,len]
  next => rfl

theorem zero_iff (ok : Block.Valid w b) :
    forecast p b = 0 ↔ patch p b = b := by
  have fee := exact_forecast p b
  constructor
  · intro zero;exact unmodified ok (by omega)
  · intro eq;rw [eq] at fee;omega

def bypass (p : Rule) (b : Block) :=
  if forecast p b = 0 then b else patch p b

theorem bypass_eq (p : Rule) (ok : Block.Valid w b) : bypass p b = patch p b := by
  rw [bypass]
  split
  next zero => exact ((zero_iff ok).mp zero).symm
  next => rfl

end RCompress.Zstd.Compact
