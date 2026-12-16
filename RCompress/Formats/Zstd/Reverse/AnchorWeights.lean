import RCompress.Formats.Zstd.Reverse.AnchorAttainment
import RCompress.Formats.Zstd.Sizing

namespace RCompress.Zstd.Backward.Anchor
open RCompress.Zstd.Quotient RCompress.Zstd.Seq

variable {qs rs : List Sequence} {vs ws : List Nat}

theorem invariant (shape : withoutOffsets qs = withoutOffsets rs) :
    (tally qs).state = (tally rs).state ∧ (tally qs).count = (tally rs).count ∧
    (tally qs).bits + offsetPrice (rs.map Sequence.offset) =
      (tally rs).bits + offsetPrice (qs.map Sequence.offset) := by
  induction qs generalizing rs with
  | nil =>
    cases rs with
    | nil => exact ⟨rfl,rfl,rfl⟩
    | cons => contradiction
  | cons q qs ih =>
    cases rs with
    | nil => contradiction
    | cons r rs =>
      simp only [withoutOffsets,List.map_cons,List.cons.injEq,Prod.mk.injEq] at shape
      obtain ⟨⟨lit,len⟩,rest⟩ := shape
      obtain ⟨state,count,eq⟩ := ih rest
      have nil : (qs = []) = (rs = []) := by
        rw [← List.length_eq_zero_iff,← List.length_eq_zero_iff,← count_eq,← count_eq,count]
      have zero : ((tally rs).count = 0) = (rs = []) := by rw [count_eq,List.length_eq_zero_iff]
      rw [show tally (q::qs) = prepend q (tally qs) by rfl,
        show tally (r::rs) = prepend r (tally rs) by rfl]
      simp only [prepend,state,count,zero,applySymbols,codes,extra,lit,len,List.map_cons,
        offsetPrice,List.map_eq_nil_iff,nil,firstPrice,true_and]
      split <;> omega

theorem offset (left : vs.length = qs.length) (right : ws.length = qs.length) :
    (tally (retag qs vs)).bits + offsetPrice ws =
      (tally (retag qs ws)).bits + offsetPrice vs := by
  have same := (without_retag qs vs left).trans (without_retag qs ws right).symm
  have eq := (invariant same).2.2
  rw [offsets_retag _ _ left,offsets_retag _ _ right] at eq
  exact eq

theorem affordable (left : vs.length = qs.length) (right : ws.length = qs.length)
    (le : offsetPrice vs ≤ offsetPrice ws) :
    sectionSize (tally (retag qs vs)) ≤ sectionSize (tally (retag qs ws)) := by
  have eq := offset left right
  have same := (without_retag qs vs left).trans (without_retag qs ws right).symm
  rw [sectionSize,sectionSize,(invariant same).2.1]
  split <;> omega

end RCompress.Zstd.Backward.Anchor
