import RCompress.Algorithms.Demand.DemandLeast

namespace RCompress.LZ.Demand
open Std

variable {p : Limits} {h out : Bytes} {ts : List Token} {cap b a c lo hi : Nat}
    {roots : Set} {s u : Script} {g : Nat → Prop}

theorem interval (run : Expands p h ts out) (low : lo ≤ h.length-p.window)
    (high : h.length+out.length ≤ hi) (cap : Nat) :
    Closed cap (fun i => lo ≤ i ∧ i ≤ hi) h.length ts := by
  induction run with
  | nil => trivial
  | @cons h t ts x y step _ ih =>
    rw [List.length_append] at high
    constructor
    · intro i _ _ _ j mem
      obtain ⟨l,r⟩ := step.address (n := i-h.length) mem
      constructor <;> omega
    · rw [← step.size,← List.length_append]
      apply ih <;> rw [List.length_append] <;> omega

theorem Least.output (ok : Least cap h.length ts roots s) (run : Expands p h ts out)
    (fits : ∀ i ∈ roots, i ≤ h.length+out.length) : s.plan.length ≤ out.length := by
  have inc : s.writes ⊆ List.range' (h.length+1) out.length := by
    intro i h
    have low := ok.shape.hi i h
    have high := ok.minimal _ (fun i mem => ⟨Nat.zero_le _,fits i mem⟩)
      (interval run (Nat.zero_le _) (Nat.le_refl _) cap) i (.inr h)
    exact List.mem_range'_1.mpr (by omega)
  simpa only [Script.writes,List.length_range',List.length_map] using
    ok.shape.once.length_le_of_subset inc

theorem Least.window (ok : Least cap h.length ts roots s) (run : Expands p h ts out)
    (fits : ∀ i ∈ roots, h.length-p.window ≤ i ∧ i ≤ h.length+out.length) :
    s.need.size ≤ min h.length p.window + 1 := by
  have one : s.need.toList.Nodup :=
    TreeSet.distinct_toList.imp fun h e => h (Nat.compare_eq_eq.mpr e)
  have inc : s.need.toList ⊆ List.range' (h.length-p.window) (min h.length p.window+1) := by
    intro i mem
    have seed := TreeSet.mem_toList.mp mem
    have high := ok.shape.lo i seed
    have low := ok.minimal _ fits (interval run (Nat.le_refl _) (Nat.le_refl _) cap) i (.inl seed)
    exact List.mem_range'_1.mpr (by omega)
  simpa only [List.length_range',TreeSet.length_toList] using one.length_le_of_subset inc

theorem Closed.smaller (ok : Closed a g b ts) (le : a ≤ c) : Closed c g b ts := by
  induction ts generalizing b with
  | nil => trivial
  | cons t ts ih =>
    rw [Closed] at ok ⊢
    exact ⟨fun i lo hi mem j src => ok.1 i lo hi mem j (Query.monotone _ le src),ih ok.2⟩

theorem savings (left : Least a b ts roots s) (right : Least c b ts roots u) (le : a ≤ c) :
    u.plan.length ≤ s.plan.length ∧ u.need.size ≤ s.need.size := by
  have subset := right.minimal _ left.covers (left.closure.smaller le)
  have sub : u.writes ⊆ s.writes := by
    intro i mem
    exact (subset i (.inr mem)).resolve_left
      (fun e => Nat.not_lt_of_ge (left.shape.lo i e) (right.shape.hi i mem))
  have tiny : u.need.toList ⊆ s.need.toList := by
    intro i mem
    have seed := TreeSet.mem_toList.mp mem
    exact TreeSet.mem_toList.mpr ((subset i (.inl seed)).resolve_right
      (fun e => Nat.not_lt_of_ge (right.shape.lo i seed) (left.shape.hi i e)))
  have one : u.need.toList.Nodup :=
    TreeSet.distinct_toList.imp fun h e => h (Nat.compare_eq_eq.mpr e)
  constructor
  · simpa only [Script.writes,List.length_map] using right.shape.once.length_le_of_subset sub
  · simpa only [TreeSet.length_toList] using one.length_le_of_subset tiny

end RCompress.LZ.Demand
