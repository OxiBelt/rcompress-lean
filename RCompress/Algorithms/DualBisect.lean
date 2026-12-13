import RCompress.Cost.PriceSlope

namespace RCompress.Brotli.Run.Dual

/-- Search offsets 0 through width, inclusive. The midpoint is kept
    because a change of optimal line can occur between adjacent prices. -/
def bisect (c : Curve) (start width : Nat) : Peak :=
  let m := start + width/2
  let tip := tangent m c
  let here := sample m tip
  if width = 0 ∨ tip.slots = 32 then here
  else if 32 < tip.slots then prefer here (bisect c (m+1) (width-width/2-1))
  else if width < 2 then here else prefer here (bisect c start (width/2-1))
termination_by width
decreasing_by all_goals omega

structure Best (c : Curve) (start width : Nat) (x : Peak) : Prop where
  observed : Valid c x
  domain : start ≤ x.price ∧ x.price ≤ start+width
  optimal : ∀ p, start ≤ p → p ≤ start+width → gain c p ≤ x.score
  work : ∀ k, width+1 < 2^k → x.probes ≤ k

variable {c : Curve} {start width : Nat} {x y : Peak}

theorem sample_best {m : Nat} (lower : start ≤ m) (upper : m ≤ start+width)
    (good : ∀ j, start ≤ j → j ≤ start+width → gain c j ≤ gain c m) :
    Best c start width (sample m (tangent m c)) := by
  have ok := sample_ok m c
  refine ⟨ok,⟨lower,upper⟩,fun j lo hi => Nat.le_trans (good j lo hi) (Nat.le_of_eq ok.symm),?_⟩
  intro k bound
  cases k with
  | zero => simp at bound
  | succ k => exact Nat.zero_lt_succ _

theorem shrink {m start' width' : Nat} (lower : start ≤ m) (upper : m ≤ start+width)
    (first : start ≤ start') (endAt : start'+width' ≤ start+width)
    (length : 2*(width'+1) ≤ width+1) (kept : Best c start' width' y)
    (cut : ∀ j, start ≤ j → j ≤ start+width →
      gain c j ≤ gain c m ∨ (start' ≤ j ∧ j ≤ start'+width')) :
    Best c start width (prefer (sample m (tangent m c)) y) := by
  have measured := sample_ok m c
  obtain ⟨valid,score,calls⟩ := choose_ok measured kept.observed
  refine ⟨valid,?_,?_,?_⟩
  · have := kept.domain
    by_cases h : (sample m (tangent m c)).score < y.score
    · simp only [prefer,ite_eq_left h];omega
    · simp only [prefer,ite_eq_right h];exact ⟨lower,upper⟩
  · intro j lo hi
    rw [score,show (sample m (tangent m c)).score = gain c m from measured]
    rcases cut j lo hi with cheap|mem
    · omega
    · have := kept.optimal j mem.1 mem.2;omega
  · intro k bound
    rw [calls,show (sample m (tangent m c)).probes = 1 by rfl]
    cases k with
    | zero => simp at bound
    | succ k =>
      rw [Nat.pow_succ] at bound
      have := kept.work k (by omega)
      omega

theorem exact_search (c : Curve) (start width : Nat) :
    Best c start width (bisect c start width) := by
  rw [bisect]
  let m := start+width/2
  have first : start ≤ m := by unfold m;omega
  have last : m ≤ start+width := by unfold m;omega
  split
  next stop =>
    apply sample_best first last
    intro j lo hi
    rcases stop with eq|full
    · rw [show j = m by omega]
      exact Nat.le_refl _
    · exact global j full
  next cont =>
    split
    next greater =>
      have later := exact_search c (m+1) (width-width/2-1)
      refine shrink first last (by unfold m;omega) (by unfold m;omega) (by omega) later ?_
      intro j lo hi
      by_cases earlier : j ≤ m
      · exact .inl (low (Nat.le_of_lt greater) earlier)
      · right;unfold m at *;omega
    next smaller =>
      have small : (tangent m c).slots ≤ 32 := Nat.le_of_not_gt smaller
      split
      next tiny =>
        apply sample_best first last
        intro j lo hi
        exact high small (by unfold m;omega)
      next =>
        have later := exact_search c start (width/2-1)
        refine shrink first last (Nat.le_refl _) (by omega) (by omega) later ?_
        intro j lo hi
        by_cases earlier : m ≤ j
        · exact .inl (high small earlier)
        · right;unfold m at *;omega
termination_by width
decreasing_by all_goals omega

end RCompress.Brotli.Run.Dual
