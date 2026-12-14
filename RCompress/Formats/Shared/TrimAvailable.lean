import RCompress.Formats.Shared.ApplyTrim

namespace RCompress.Shared.Selection
open Wire Brotli Retention

variable {s : Standard} {large : Bool} {limit : Nat} {dict xs out : Bytes} {q : Catalog}

theorem nonempty (read : plan s large limit dict xs = some q) :
    ∃ j k, (j,k) ∈ q.menu ∧ j ≤ q.report.source.bits ∧ k ≤ q.dictionary.lz.length := by
  obtain ⟨_,_,win,_,_,ss,_,_,_,_,eq,_⟩ := plan_iff.mp read
  let i := q.report.source.bits
  let d := q.dictionary.lz.length
  let cap := ceiling q.report.source
  have lo : 10 ≤ i := win.1
  have hi : i ≤ cap := by
    have yes := win.2
    unfold i cap ceiling
    split at yes <;> simp_all
  have bound : q.report.budget = accumulate (size i) d ss := by
    rw [accumulate_eq,eq]
    simp only [File.compile,List.size_toArray,d,i,size,Window.size]
  have ok : q.report.budget.Valid (size i) d := by
    rw [bound,accumulate_eq,canonical]
    exact (Retention.valid ..).clipped
  have source : Admitted q.report.budget i d cap i d := by
    rw [bound,admitted]
    exact ⟨lo,hi,Nat.le_refl _,fun _ _ => rfl⟩
  obtain ⟨j,inside,level,less⟩ := capacity ok lo source
  exact ⟨_,_,(frontier_iff ok lo).mpr ((minimal_iff ok lo).mpr ⟨inside,rfl⟩),level,less⟩

theorem domain :
    (∃ q, plan s large limit dict xs = some q ∧ q.decoded = out ∧ q.menu ≠ []) ↔
      Shared.decompress s large dict limit xs = some out := by
  rw [← original,Option.map_eq_some_iff]
  constructor
  · rintro ⟨_,read,eq,_⟩; exact ⟨_,read,eq⟩
  · rintro ⟨_,read,eq⟩
    obtain ⟨_,_,hit,_⟩ := nonempty read
    exact ⟨_,read,eq,List.ne_nil_of_mem hit⟩

end RCompress.Shared.Selection
