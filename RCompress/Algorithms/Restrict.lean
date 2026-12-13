import RCompress.Algorithms.CanonicalSpans
import RCompress.Algorithms.Deferred

namespace RCompress.LZ.Span

variable {floor cap : Nat} {xs : List Span}

theorem restricted_top {s : Span} (h : s ∈ restrict cap xs) : s.hi ≤ cap := by
  obtain ⟨v,_,e⟩ := List.mem_filterMap.mp h
  rw [(clamped e).2];exact Nat.min_le_right ..

theorem high_floor (cap floor : Nat) (xs : List Span) :
    trim (min floor cap) (restrict cap xs) = trim floor (restrict cap xs) := by
  by_cases low : floor ≤ cap
  · rw [Nat.min_eq_left low]
  rw [Nat.min_eq_right (by omega),Graph.all_short (fun _ h => restricted_top h)]
  exact (Graph.all_short (fun _ h => Nat.le_trans (restricted_top h) (by omega))).symm

theorem trim_restrict (low : ∀ s ∈ xs, s.lo ≤ floor+1) (cap : Nat) :
    trim floor (restrict cap xs) = restrict cap (trim floor xs) := by
  induction xs generalizing floor with
  | nil => rfl
  | cons s ss ih =>
    obtain ⟨h,tail⟩ := List.forall_mem_cons.mp low
    by_cases small : cap ≤ floor
    · rw [Graph.all_short (fun _ hit => Nat.le_trans (restricted_top hit) small)]
      symm
      unfold restrict
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro t hit
      obtain ⟨v,m,eq⟩ := List.mem_filterMap.mp hit
      have lt := (trim_sound (List.forall_mem_cons.mpr ⟨h,tail⟩) m).1
      have := (clamped eq).1;omega
    have yes : s.lo ≤ cap := by omega
    have step : restrict cap (s::ss) = s.clip cap :: restrict cap ss := by
      simp [restrict,clamp,yes]
    rw [step]
    conv => lhs;rw [trim]
    conv => rhs;rw [trim]
    by_cases gain : floor < s.hi
    · have more : floor < (s.clip cap).hi := by simp [clip];omega
      rw [ite_eq_left gain,ite_eq_left more]
      conv => rhs;rw [restrict,List.filterMap_cons]
      have a : floor+1 ≤ cap := by omega
      simp only [clamp,clip,a,↓reduceIte]
      have recEq := ih (floor := s.hi) (fun v m => Nat.le_trans (tail v m) (by omega))
      rw [high_floor,recEq]
      rfl
    · have miss : ¬ floor < (s.clip cap).hi := by simp [clip];omega
      rw [ite_eq_right gain,ite_eq_right miss]
      exact ih tail

theorem flat_clip (xs : List Span) (cap : Nat) :
    (restrict cap xs).flatMap tokens = xs.flatMap (fun s => (s.clip cap).tokens) := by
  induction xs with
  | nil => rfl
  | cons s ss ih =>
    rw [restrict,List.filterMap_cons,clamp,List.flatMap_cons]
    by_cases yes : s.lo ≤ cap
    · rw [ite_eq_left yes];dsimp only;rw [List.flatMap_cons,← ih];rfl
    · rw [ite_eq_right yes];dsimp only
      have empty : (s.clip cap).tokens = [] := by
        rw [tokens,clip];dsimp only
        rw [show min s.hi cap+1-s.lo = 0 by omega];rfl
      rw [empty,List.nil_append];exact ih

theorem reorder_restrict (f : Nat → Nat) (xs : List Span) (cap : Nat) :
    restrict cap (Graph.reorder f xs) = Graph.reorder f (restrict cap xs) := by
  exact Fee.commute (fun s => f s.distance) (fun s => f s.distance) (clamp cap) xs
    (fun _ _ h => by rw [(clamped h).2];rfl)

end RCompress.LZ.Span
