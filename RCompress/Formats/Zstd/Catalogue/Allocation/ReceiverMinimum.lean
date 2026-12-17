import RCompress.Formats.Zstd.Catalogue.Allocation.ShrinkSeries
import RCompress.Formats.Zstd.Catalogue.Relabel.RenamedCost

namespace RCompress.Zstd.Catalogue.Allocation
open Relabel

def optimize {c : Contract} (a : Store c) (es : List Entry) (pool : List Nat) (xs : Bytes) :
    Option (Store c × Bytes) := do
  if c.scope = Scope.localUse ∧ pool.Nodup ∧ pool.all (· < 2^32) then
    let fs ← readSeries (xs.length/8) xs
    let ids := es.map Entry.slot
    if ids.length ≤ (usable fs ids pool).length then
      remap a es (allocate fs ids pool) xs
    else none
  else none

variable {c : Contract} {a : Store c} {es : List Entry} {fs : List Frame}
  {pool : List Nat} {xs out : Bytes}

theorem least (scope : c.scope = .localUse) (left : provision c es = .ok a)
    (wire : Series fs xs) (ne : xs ≠ []) (ok : Joined (FrameOutput a.settings) fs out)
    (small : FiniteIds pool) (uniq : pool.Nodup)
    (enough : es.length ≤ (usable fs (es.map Entry.slot) pool).length) :
    ∃ b ys, optimize a es pool xs = some (b,ys) ∧
      (∀ k, Zstd.decode a.settings k xs = Zstd.decode b.settings k ys) ∧
      ∀ f, Legal fs (es.map Entry.slot) pool f → ∀ q zs,
        remap a es f xs = some (q,zs) → ys.length ≤ zs.length := by
  have menu : Menu (es.map Entry.slot) (usable fs (es.map Entry.slot) pool) := by
    have clean := ((provisionable ..).mp ⟨_,left⟩).1
    refine ⟨clean,?_,by rwa [List.length_map]⟩
    rw [usable]
    split
    · exact uniq.sublist List.filter_sublist
    · exact uniq
  obtain ⟨legal,best⟩ := allocation menu
  obtain ⟨b,ys,hit⟩ := possibleRoute scope left wire ne ok legal small
  refine ⟨b,ys,?_,exactResponse hit,?_⟩
  · have range : pool.all (· < 2^32) = true := by
      simp only [List.all_eq_true,decide_eq_true_eq]
      exact small
    simpa only [optimize,scope,uniq,range,and_self,↓reduceIte,series_iff.mpr wire,
      Option.bind_eq_bind,Option.bind_some,menu.enough] using hit
  · intro f alt q zs other
    exact (compareBytes wire (remapIff.mp hit).2 (remapIff.mp other).2).mpr (best _ alt)

end RCompress.Zstd.Catalogue.Allocation
