import RCompress.Cost.RunSolver

namespace RCompress.LZ

theorem Span.trim_count (ss : List Span) (floor n : Nat) (le : floor < n) :
    n ≤ floor + ((trim floor ss).flatMap Span.tokens).length ↔ ∃ s ∈ ss, n ≤ s.hi := by
  induction ss generalizing floor with
  | nil => simp [trim,Nat.not_le.mpr le]
  | cons s ss ih =>
    have cons : (∃ t ∈ s :: ss, n ≤ t.hi) ↔ n ≤ s.hi ∨ ∃ t ∈ ss, n ≤ t.hi := by
      simp [or_and_right,exists_or]
    rw [trim,cons]
    split
    next more =>
      rw [List.flatMap_cons,List.length_append,tokens,List.length_map,List.length_range']
      dsimp only
      by_cases yes : n ≤ s.hi
      · exact iff_of_true (by omega) (.inl yes)
      rw [← ih s.hi (by omega)]
      omega
    next => rw [← ih floor le];omega

namespace Graph
open Bellman

variable {g : Graph} {i n : Nat}

theorem counts (sorted : g.Ordered) (i n : Nat) :
    (minimum g.limits ≤ n ∧ n < minimum g.limits + (g.meter i).priced) ↔
      ∃ d, g.Allowed i (.copy d n) := by
  have h := (g.metered_spec i (minimum g.limits-1) {} g.depth (HashIndex.row g.index i)).2.2
  change (g.meter i).priced = 0 + ((g.spans i).flatMap Span.tokens).length at h
  rw [h,Nat.zero_add,spans_eq sorted,thin]
  have pos : 0 < minimum g.limits := Nat.lt_of_lt_of_le (by decide : 0 < 1) (Nat.le_max_left ..)
  constructor
  · rintro ⟨minLt,less⟩
    obtain ⟨s,mem,hi⟩ := (Span.trim_count (g.candidates i) (minimum g.limits-1) n (by omega)).mp
      (by omega)
    exact ⟨_,span_iff.mp ⟨s,mem,rfl,(bounds mem).1.symm ▸ minLt,hi⟩⟩
  · rintro ⟨d,ok⟩
    obtain ⟨s,mem,_,lo,hi⟩ := span_iff.mpr ok
    rw [(bounds mem).1] at lo
    have := (Span.trim_count (g.candidates i) (minimum g.limits-1) n (by omega)).mpr ⟨s,mem,hi⟩
    omega

private theorem interval_eq {x y l : Nat}
    (h : ∀ n, (l ≤ n ∧ n < l+x) ↔ (l ≤ n ∧ n < l+y)) : x = y := by
  have := h (l+x)
  have := h (l+y)
  omega

theorem partition_count {a : Buffer} {limits : Limits} {slots : Nat}
    (aux : Secondary (fullGraph limits a slots)) (long : 3 ≤ limits.minLength)
    (i : Nat) :
    let total := ((fullGraph limits a slots).meter i).priced
    let short := ((aux.first i).meter i).priced
    let rest := ((aux.second i).meter i).priced
    short = min total (aux.cutoff i + 1 - minimum limits) ∧
    rest = total - short := by
  intro total short rest
  have sorted : (fullGraph limits a slots).Ordered := order _ _ _ _
  have left (n : Nat) :
      (minimum limits ≤ n ∧ n < minimum limits + short) ↔
      (minimum limits ≤ n ∧ n < minimum limits + total) ∧ n ≤ aux.cutoff i := by
    erw [counts (g := aux.first i) sorted i n,counts sorted i n]
    simp only [Secondary.first_iff,exists_and_right]
  have right (n : Nat) :
      (max (minimum limits) (aux.cutoff i+1) ≤ n ∧
        n < max (minimum limits) (aux.cutoff i+1) + rest) ↔
      (minimum limits ≤ n ∧ n < minimum limits + total) ∧ aux.cutoff i < n := by
    have eq : max (minimum limits) (aux.cutoff i+1) = minimum (aux.second i).limits := by
      change max (max 1 limits.minLength) _ = max 1 (max _ limits.minLength)
      omega
    erw [eq,counts (g := aux.second i) aux.sorted i n,counts sorted i n]
    simp only [Secondary.full_second aux long,exists_and_right]
  have shortEq : short = min total (aux.cutoff i+1-minimum limits) := by
    apply interval_eq (l := minimum limits)
    intro n
    rw [left]
    omega
  refine ⟨shortEq,interval_eq (l := max (minimum limits) (aux.cutoff i+1)) ?_⟩
  intro n
  rw [right]
  omega

theorem unit_count (cover : UnitCoverage g i) (order : g.Ordered) :
    (g.meter i).priced = cap g.limits g.input i - (minimum g.limits-1) := by
  have lo := (g.meter_cost i order).2.2
  have pos : 0 < minimum g.limits := Nat.lt_of_lt_of_le (by decide : 0 < 1) (Nat.le_max_left ..)
  by_cases live : minimum g.limits ≤ cap g.limits g.input i
  · have := ((counts order i _).mpr ⟨_,cover _ live (Nat.le_refl _)⟩).2
    omega
  · omega

theorem guarded_count {a : Buffer} {limits : Limits} {slots : Nat}
    (aux : Secondary (fullGraph limits a slots)) (long : 3 ≤ limits.minLength)
    (win : 1 ≤ limits.window) (i : Nat) (cut : aux.cutoff i ≤ RunEnds.count a i) :
    (runWork aux i).priced = ((fullGraph limits a slots).meter i).priced := by
  have sorted : (fullGraph limits a slots).Ordered := order _ _ _ _
  obtain ⟨short,rest⟩ := partition_count aux long i
  have low : (leftWork aux i).priced = ((aux.first i).meter i).priced := by
    rw [leftWork]
    split
    next hit =>
      obtain ⟨pos,agree⟩ := of_decide_eq_true hit
      exact (unit_count (covered long win aux cut pos agree) sorted).symm
    next => rfl
  have bound := (((fullGraph limits a slots).meter_cost i sorted).2.2)
  change ((fullGraph limits a slots).meter i).priced ≤ cap limits a i - (minimum limits-1) at bound
  have pos : 0 < minimum limits := Nat.lt_of_lt_of_le (by decide : 0 < 1) (Nat.le_max_left ..)
  rw [runWork]
  split
  next shortRow =>
    change aux.cutoff i < minimum limits at shortRow
    omega
  next =>
    split
    next small =>
      change cap limits a i ≤ aux.cutoff i at small
      rw [low]
      omega
    next =>
      simp only [Work.plus,low]
      omega

end Graph
end RCompress.LZ
