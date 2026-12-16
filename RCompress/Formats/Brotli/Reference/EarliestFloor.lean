import RCompress.Formats.Brotli.Reference.RepeatedBinding

namespace RCompress.Brotli.Singleton
open Wire Encode

namespace Boundary
open Shared Shared.Routing

/-- The address cannot be replaced by an ordinary one at
    the same base length. This permits aliases in the extended range. -/
structure Required (s : Standard) (large : Bool) (f : Shared.File)
    (n id : Nat) (out : Bytes) : Prop extends Beyond s large f n id out where
  unique : ∀ j, SourceHit s large f n j out → ordinaryMax < address f j

variable {s : Standard} {large : Bool} {f : Shared.File} {n id : Nat} {out raw : Bytes}

theorem minimumRequired (h : Required s large f n id out)
    (encoded : Shared.File.WireWord large f raw) : exclusiveSize ≤ raw.length := by
  apply Nat.le_of_not_gt
  intro small
  obtain ⟨j,_,hit,old⟩ := aliasHit h.toBeyond encoded small
  exact (Nat.not_le_of_gt (h.unique j hit)) old

theorem forced (h : Required s large f n id out)
    (j : Nat) (hit : SourceHit s large f n j out) (c : Choice)
    (ok : c.Valid (address f j)) : c.window.large = true := by
  have valid := ok.2
  cases eq : c.window.large with
  | true => rfl
  | false =>
    rw [eq] at valid
    exact (Nat.not_le_of_gt (h.unique j hit) (regularLow valid).2.2).elim

theorem firstBeyond (h : Beyond s large f n id out)
    (first : ∀ j, SourceHit s large f n j out → id ≤ j) : Required s large f n id out := by
  refine ⟨h,?_⟩
  intro j found
  have lo := first j found
  have d := h.far
  unfold address at d ⊢
  omega

theorem gap : exclusiveSize = 2230017 ∧ exclusiveSize = firstSize+769 := by decide

end Boundary

end RCompress.Brotli.Singleton
