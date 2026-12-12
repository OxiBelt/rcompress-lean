import RCompress.Algorithms.TrimSpans

namespace RCompress.LZ.Graph
open HashIndex

/-- Ask only for a strict extension of the lengths already priced. -/
def extension (g : Graph) (i j prior : Nat) :=
  if j < i ∧ i-j ≤ g.limits.window then
    longer g.input i j prior (cap g.limits g.input i)
  else 0

def rising (g : Graph) (i prior : Nat) : Nat → List Nat → List Span
  | 0, _ | _, [] => []
  | k+1,j::js =>
    if cap g.limits g.input i ≤ prior ∨ g.limits.window < i-j then []
    else
      let len := g.extension i j prior
      if prior < len then ⟨i-j,prior+1,len⟩ :: rising g i len k js
      else rising g i prior k js

def spans (g : Graph) (i : Nat) :=
  g.rising i (minimum g.limits-1) g.depth (row g.index i)

variable {g : Graph} {i j prior : Nat} {s : Span} {js : List Nat}

theorem new_iff (enough : minimum g.limits ≤ prior+1) :
    prior < g.extension i j prior ↔ ∃ r, g.test i j = some r ∧ prior < r.hi := by
  rw [extension,test]
  split
  next valid =>
    simp only [longer_eq,matchLength,Nat.sub_sub_self (Nat.le_of_lt valid.1)]
    let top := compareAt g.input i j (cap g.limits g.input i)
    by_cases h : prior < top
    · have ok := Nat.le_trans enough h
      unfold top at h ok
      simp [h,ok]
    · unfold top at h
      rw [ite_eq_right h]
      split <;> simp [h]
  next => simp

theorem extend_hit (test : g.test i j = some s) (strict : prior < s.hi) :
    g.extension i j prior = s.hi := by
  simp only [Graph.test] at test
  split at test
  next legal =>
    split at test
    next =>
      cases test
      simp only [matchLength,Nat.sub_sub_self (Nat.le_of_lt legal.1)] at strict ⊢
      rw [extension,ite_eq_left legal,longer_eq,ite_eq_left strict]
    next => contradiction
  next => contradiction

theorem all_short {ss : List Span} (h : ∀ v ∈ ss, v.hi ≤ prior) :
    Span.trim prior ss = [] := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    obtain ⟨small,rest⟩ := List.forall_mem_cons.mp h
    rw [Span.trim,ite_eq_right (Nat.not_lt_of_ge small),ih rest]

theorem rising_eq (g : Graph) (i prior depth : Nat) (js : List Nat)
    (low : minimum g.limits ≤ prior+1) (sorted : js.Pairwise (· > ·)) :
    g.rising i prior depth js = Span.trim prior ((js.take depth).filterMap (g.test i)) := by
  induction depth generalizing prior js with
  | zero => rfl
  | succ k ih =>
    cases js with
    | nil => rfl
    | cons j js =>
      obtain ⟨order,tail⟩ := List.pairwise_cons.mp sorted
      rw [rising]
      split
      next stop =>
        symm
        apply all_short
        intro s mem
        obtain ⟨z,inside,hit⟩ := List.mem_filterMap.mp mem
        have hi := (tested hit).2.2.2.2.1
        have le : z ≤ j := by
          rcases List.mem_cons.mp (List.take_subset _ _ inside) with rfl | later
          · exact Nat.le_refl _
          · exact Nat.le_of_lt (order _ later)
        have test : i-z ≤ g.limits.window := by
          simp only [Graph.test] at hit
          split at hit
          next allowed => exact allowed.2
          next => contradiction
        omega
      next =>
        rw [List.take_succ_cons,List.filterMap_cons]
        dsimp only
        cases hit : g.test i j with
        | none =>
          have miss : ¬ prior < g.extension i j prior := by rw [new_iff low,hit];simp
          rw [ite_eq_right miss]
          exact ih _ _ low tail
        | some s =>
          dsimp only
          rw [Span.trim]
          by_cases gain : prior < s.hi
          · rw [extend_hit hit gain,ite_eq_left gain,ite_eq_left gain,(tested hit).2.1,
              ih _ _ (by omega) tail]
          · have miss : ¬ prior < g.extension i j prior := by rw [new_iff low,hit];simp [gain]
            rw [ite_eq_right miss,ite_eq_right gain]
            exact ih _ _ low tail

theorem spans_eq (ok : g.Ordered) (i : Nat) : g.spans i = g.thin i :=
  g.rising_eq i _ _ _ (by omega) (ok i)

theorem one_per_length (ok : g.Ordered) (i : Nat) :
    ((g.spans i).flatMap Span.tokens).length ≤ cap g.limits g.input i - (minimum g.limits-1) := by
  rw [spans_eq ok]; exact thin_bound ..

end RCompress.LZ.Graph
