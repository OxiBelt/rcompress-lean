import RCompress.Spec.LZ

/-! A monotone prefix observation and binary search with a reusable
    checkpoint at the last known failure. No initial feasibility test.
    The upper sentinel is one byte beyond the end. -/
namespace RCompress.Cuts

structure Machine (α : Type) where
  feed : α → Bytes → α
  hit : α → Bool
  append : ∀ s xs ys, feed s (xs ++ ys) = feed (feed s xs) ys
  stable : ∀ s, hit s = true → ∀ ys, hit (feed s ys) = true

structure Answer where
  index : Nat
  tests : Nat
  bytes : Nat
  deriving Repr, BEq, DecidableEq

def Answer.step (a : Answer) (prior amount : Nat) :=
  Answer.mk (prior+a.index) (a.tests+1) (a.bytes+amount)

def pivot (n : Nat) := (n+1)/2

variable {α : Type}

namespace Machine

def check (m : Machine α) (s : α) (xs : Bytes) (i : Nat) := m.hit (m.feed s (xs.take i))

theorem monotone (m : Machine α) (s : α) (xs : Bytes) {i j : Nat} (le : i ≤ j)
    (hit : m.check s xs i = true) : m.check s xs j = true := by
  have h := m.stable _ hit ((xs.drop i).take (j-i))
  change m.hit (m.feed (m.feed s (xs.take i)) _) = true at h
  rwa [← m.append,← List.take_add,Nat.add_sub_cancel' le] at h

def search (m : Machine α) (s : α) (xs : Bytes) : Answer :=
  if xs = [] then ⟨1,0,0⟩ else
    let half := pivot xs.length
    let tested := m.feed s (xs.take half)
    if m.hit tested then
      (m.search s (xs.take (half-1))).step 0 half
    else (m.search tested (xs.drop half)).step half half
termination_by xs.length
decreasing_by
  all_goals
    have : 0 < xs.length := List.length_pos_iff.mpr (by assumption)
    simp only [List.length_take,List.length_drop,pivot]
    omega

def Exact (m : Machine α) (s : α) (xs : Bytes) (cut : Nat) :=
  0 < cut ∧ cut ≤ xs.length+1 ∧
  ∀ i, 0 < i → i ≤ xs.length → (m.check s xs i = true ↔ cut ≤ i)

theorem shift (m : Machine α) (s : α) (xs : Bytes) (a b : Nat) :
    m.check s xs (a+b) = m.check (m.feed s (xs.take a)) (xs.drop a) b := by
  rw [check,check,List.take_add,m.append]

theorem search_exact (m : Machine α) (s : α) (xs : Bytes) :
    m.Exact s xs (m.search s xs).index := by
  rw [search]
  split
  next empty =>
    subst xs
    exact ⟨by decide,by decide,by intro i lo hi;simp at hi;omega⟩
  next ne =>
    have pos := List.length_pos_iff.mpr ne
    have splitSize : 0 < pivot xs.length ∧ pivot xs.length ≤ xs.length := by
      unfold pivot;omega
    dsimp only
    split
    next yes =>
      obtain ⟨p,upper,character⟩ := search_exact m s (xs.take (pivot xs.length-1))
      rw [List.length_take] at upper
      simp only [Answer.step,Nat.zero_add]
      refine ⟨p,by omega,?_⟩
      intro i lo hi
      by_cases earlier : i < pivot xs.length
      · have prev := character i lo (by rw [List.length_take];omega)
        rw [check,List.take_take,Nat.min_eq_left (by omega : i ≤ pivot xs.length-1)] at prev
        exact prev
      · exact iff_of_true (m.monotone s xs (Nat.le_of_not_gt earlier) yes) (by omega)
    next no =>
      let mid := m.feed s (xs.take (pivot xs.length))
      obtain ⟨p,upper,character⟩ := search_exact m mid (xs.drop (pivot xs.length))
      rw [List.length_drop] at upper
      change Exact m s xs (pivot xs.length + (m.search mid (xs.drop (pivot xs.length))).index)
      refine ⟨by omega,by omega,?_⟩
      intro i lo hi
      by_cases early : i ≤ pivot xs.length
      · exact iff_of_false (fun h => no (m.monotone s xs early h)) (by omega)
      · have later := character (i-pivot xs.length) (by omega) (by rw [List.length_drop];omega)
        have eq := m.shift s xs (pivot xs.length) (i-pivot xs.length)
        rw [Nat.add_sub_cancel' (by omega)] at eq
        rw [eq,later]
        omega
termination_by xs.length
decreasing_by all_goals simp only [List.length_take,List.length_drop];omega

end Machine
end RCompress.Cuts
