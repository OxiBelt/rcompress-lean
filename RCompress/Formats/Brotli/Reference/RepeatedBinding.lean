import RCompress.Formats.Brotli.Reference.UniqueTables

namespace RCompress.Brotli.Singleton
open Wire Encode

namespace Boundary
open Shared Shared.Routing

theorem original {d : Dictionary} {n id : Nat} {out : Bytes} {ds : List Dictionary}
    (hit : Static n ds id out) (one : ∀ x ∈ ds, x = d) :
    ∃ j, j < d.capacity n ∧ d.Ref n j out := by
  induction hit with
  | @first x xs k result ref =>
    have same := one x List.mem_cons_self
    subst x
    exact ⟨k,Dictionary.available.mp ⟨_,ref⟩,ref⟩
  | later _ _ ih => exact ih (fun e h => one _ (List.mem_cons_of_mem _ h))

variable {s : Standard} {large : Bool} {file : Shared.File} {n id : Nat} {out raw : Bytes}

theorem aliasHit (h : Beyond s large file n id out)
    (encoded : Shared.File.WireWord large file raw) (small : raw.length < exclusiveSize) :
    ∃ j < id, SourceHit s large file n j out ∧ address file j ≤ ordinaryMax := by
  obtain ⟨d,ds,order,good,same,hit⟩ := identical h encoded small
  obtain ⟨j,bound,ref⟩ := original hit (List.forall_mem_cons.mpr ⟨rfl,same⟩)
  have cap := capacity_bound good n
  have high := h.far
  obtain ⟨_,_,eq⟩ := layout encoded
  unfold address ordinaryMax at high ⊢
  unfold exclusiveSize firstSize at small
  exact ⟨j,by omega,⟨h.valid,h.low,h.high,_,order,.first ref⟩,by omega⟩

theorem aliasWord (h : Beyond s large file n id out)
    (encoded : Shared.File.WireWord large file raw) (small : raw.length < exclusiveSize)
    (nonempty : 0 < out.length) :
    ∃ j < id, Spelling s large file n j out (encode file n j out.length) ∧
      (choose (address file j)).window.large = false ∧
      (encode file n j out.length).length ≤ 13 := by
  obtain ⟨j,le,hit,old⟩ := aliasHit h encoded small
  obtain ⟨lo,_,hi,_⟩ := safe hit
  exact ⟨j,le,(optimalAt hit nonempty).1,by rw [choose,ite_eq_left old];rfl,
    by rw [lengthsExact hit];exact (atMost lo hi n).2 old⟩

end Boundary

end RCompress.Brotli.Singleton
