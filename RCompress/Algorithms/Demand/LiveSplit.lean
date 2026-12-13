import Std

namespace RCompress.LZ.Demand
open Std

abbrev Set := TreeSet Nat

theorem maximum {s : Set} {k : Nat} (h : s.max? = some k) :
    k ∈ s ∧ ∀ i ∈ s, i ≤ k := by
  simpa only [TreeSet.max?_eq_some_iff_mem_and_forall,LawfulOrderOrd.isLE_compare] using h

theorem smaller {s : Set} {k : Nat} (mem : k ∈ s) : (s.erase k).size < s.size := by
  have pos : 0 < s.size := by
    rw [← TreeSet.length_toList]
    exact List.length_pos_of_mem (TreeSet.mem_toList.mpr mem)
  rw [TreeSet.size_erase,ite_eq_left (TreeSet.contains_iff_mem.mpr mem)];omega

/-- Descending pop order. Only positions strictly beyond b are removed. -/
def carve (b : Nat) (s : Set) : Set × List Nat :=
  match _h : s.max? with
  | none => (s,[])
  | some k =>
    if b < k then
      let (left,localCuts) := carve b (s.erase k)
      (left,k::localCuts)
    else (s,[])
termination_by s.size
decreasing_by exact smaller (maximum _h).1

theorem partition (b : Nat) (s : Set) (i : Nat) :
    (i ∈ (carve b s).1 ↔ i ∈ s ∧ i ≤ b) ∧
    (i ∈ (carve b s).2 ↔ i ∈ s ∧ b < i) := by
  rw [carve]
  split
  next none =>
    have no : i ∉ s := by
      intro h
      have := TreeSet.isSome_max?_of_mem h
      rw [none] at this;contradiction
    simp [no]
  next k hit =>
    have h := maximum hit
    split
    next high =>
      obtain ⟨lo,hi⟩ := partition b (s.erase k) i
      simp only [List.mem_cons,lo,hi,TreeSet.mem_erase]
      grind
    next low =>
      simp only [List.not_mem_nil]
      grind
termination_by s.size
decreasing_by apply smaller;apply (maximum (by assumption)).1

theorem unique (b : Nat) (s : Set) : (carve b s).2.Nodup := by
  rw [carve]
  split
  next => exact .nil
  next k hit =>
    split
    next high =>
      exact List.nodup_cons.mpr ⟨by simp [(partition b (s.erase k) k).2,TreeSet.mem_erase],
        unique b (s.erase k)⟩
    next => exact .nil
termination_by s.size
decreasing_by apply smaller;apply (maximum (by assumption)).1

end RCompress.LZ.Demand
