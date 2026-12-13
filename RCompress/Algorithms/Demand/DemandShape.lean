import RCompress.Algorithms.Demand.DemandStep

namespace RCompress.LZ.Demand

def Script.writes (s : Script) := s.plan.map finish
def Script.has (s : Script) (i : Nat) := i ∈ s.need ∨ i ∈ s.writes

structure Shape (s : Script) (b : Nat) : Prop where
  lo : ∀ i ∈ s.need, i ≤ b
  hi : ∀ i ∈ s.writes, b < i
  once : s.writes.Nodup

variable {p : Limits} {h x : Bytes} {t : Token} {s : Script} {b cap i : Nat}

theorem addresses (cap b : Nat) (t : Token) (s : Script) :
    (advance cap b t s).writes = (carve b s.need).2 ++ s.writes := by
  rw [Script.writes,advance]
  simp only [List.map_append,List.map_map]
  have e : List.map (finish ∘ atPos b t) (carve b s.need).2 = (carve b s.need).2 := by
    refine (List.map_congr_left (g := id) ?_).trans (List.map_id _)
    intro i mem
    exact Nat.add_sub_of_le (Nat.le_of_lt (((partition b s.need i).2).mp mem).2)
  rw [e];rfl

theorem Shape.keep (ok : Shape s (h.length+t.size)) (step : Step p h t x) (cap : Nat) :
    Shape (advance cap h.length t s) h.length := by
  constructor
  · intro i mem
    rcases grows.mp mem with small|⟨j,_,_,src⟩
    · exact small.2
    · exact (step.address src).2
  · intro i mem
    rw [addresses,List.mem_append,(partition _ _ _).2] at mem
    rcases mem with small|later
    · exact small.2
    · exact Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (ok.hi i later)
  · rw [addresses,List.nodup_append]
    refine ⟨unique ..,ok.once,?_⟩
    intro i mem j other eq
    subst j
    have a := ok.lo _ (((partition ..).2).mp mem).1
    exact Nat.not_lt_of_ge a (ok.hi _ other)

theorem union_iff :
    (advance cap b t s).has i ↔ s.has i ∨
      ∃ j ∈ s.need, b < j ∧ i ∈ (atPos b t j).needs cap := by
  rw [Script.has,grows,addresses,List.mem_append,(partition ..).2,Script.has]
  grind

theorem after_iff (step : Step p h t x) (gt : h.length < i) :
    (advance cap h.length t s).has i ↔ s.has i := by
  rw [union_iff]
  refine or_iff_left ?_
  rintro ⟨_,_,_,mem⟩
  exact Nat.not_le_of_gt gt (step.address mem).2

end RCompress.LZ.Demand
