import RCompress.Experiments.PeakStream
import RCompress.Spec.NarrowCoding

namespace RCompress.Brotli.Limit
open Wire

theorem wordSize (p : Distances) (ok : p.Physical) : p.cutoff 31 ≤ 544 := by
  have top : ∀ post : Fin 4, ∀ direct : Fin 121, ∀ wide : Bool,
      (Distances.mk post.val direct.val wide).cutoff 31 ≤ 544 := by decide +kernel
  exact top ⟨p.postBits,Nat.lt_succ_of_le ok.1⟩ ⟨p.direct,Nat.lt_succ_of_le ok.2⟩ p.large

theorem narrowSize {xs r : Bits} {s : Categories} {c : Coding} {large : Bool}
    (read : (Bounded.codingAt 31 large).run xs = some ((s,c),r)) :
    xs.length ≤ budget 544+r.length := by
  obtain ⟨full,safe⟩ := (Narrow.coding_iff ..).mp read
  obtain ⟨_,_,h,cost⟩ := withCap full
  apply cost _ (by decide)
  intro a mem
  have cap : a.Limited c.params.alphabet :=
    fun i live => Nat.lt_of_lt_of_le (h.active _ mem i live) (c.params.in_alphabet 63)
  have on := (Narrow.narrow_ok cap).mpr (safe a (by simpa using mem))
  have low := (Bounded.accepted h.physical (by decide : 13 ≤ 31) cap).mp on
  exact fun i live => Nat.lt_of_lt_of_le (low i live) (wordSize c.params h.physical)

namespace Peak

theorem permitted (flag : Design) :
    Narrow.Safe (tables flag) ↔ flag.used ≤ (params flag).cutoff 31 := by
  have legal : (params flag).Physical := ⟨Nat.le_refl _,Nat.le_refl _⟩
  have size := extent flag
  have ok := input size.2.2 size.2.1
  have bound : (distanceCode flag).Limited (params flag).alphabet :=
    prefix_limited (header_read ok [])
  have result : Narrow.Fits (params flag) (distanceCode flag) ↔
      flag.used ≤ (params flag).cutoff 31 := by
    rw [← Narrow.narrow_ok bound,Bounded.accepted legal (by decide : 13 ≤ 31) bound,
      distanceCode,tree_eq ok,Bounded.last_live ok.last (Run.Aux.fill_book ok),count _ _ flag.lo]
  rw [Narrow.Safe]
  simp only [tables,List.toList_toArray,List.mem_replicate]
  constructor
  · intro h;exact result.mp (h _ ⟨by decide,rfl⟩)
  · rintro low _ ⟨_,rfl⟩;exact result.mpr low

theorem sharp31 : (Bounded.codingAt 31 true).accepts (state,tables narrow) (headerBits narrow) ∧
    (headerBits narrow).length = 2249794 ∧
    ∀ c xs, (Bounded.codingAt 31 true).accepts c xs → xs.length ≤ (headerBits narrow).length := by
  have ok : Narrow.Safe (tables narrow) := (permitted narrow).mpr (by decide +kernel)
  refine ⟨?_,?_,?_⟩
  · apply accept_of_run
    have parser := acceptedHeader narrow []
    rw [List.append_nil] at parser
    exact (Narrow.coding_iff ..).mpr ⟨parser,ok⟩
  · rw [headerSize];decide +kernel
  · rintro ⟨s,c⟩ xs read
    have length := narrowSize (Grammar.run_append _ read [])
    rw [headerSize,show narrow.used = 544 from rfl];simpa using length

theorem over31 : ¬Narrow.Safe (tables beyond) ∧ ¬Narrow.Safe (tables (widest true)) := by
  rw [permitted,permitted];decide +kernel

end Peak
end RCompress.Brotli.Limit
