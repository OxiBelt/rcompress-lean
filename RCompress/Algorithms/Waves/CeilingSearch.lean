import RCompress.Algorithms.Waves.CeilingIntervals

namespace RCompress.LZ.Wave.Rebase.Search

abbrev Region := Nat → Nat × Nat

/-- Successful probes can lower the right endpoint to the first
    equivalent index. Failures skip to the first different index. -/
def jump (test : Nat → Bool) (region : Region) (a b : Nat) : Nat × Nat :=
  if b ≤ a then (a,0) else
    let m := a+(b-a)/2
    let r := region m
    let ans := if test m then jump test region a (min m (max a r.1))
      else jump test region (max (m+1) (min b r.2)) b
    (ans.1,ans.2+1)
termination_by b-a
decreasing_by all_goals omega

structure Stable (test : Nat → Bool) (region : Region) (a b : Nat) : Prop where
  rises : ∀ i j, i ≤ j → test i → test j
  same : ∀ i, a ≤ i → i < b →
    (region i).1 ≤ i ∧ i < (region i).2 ∧
    ∀ j, a ≤ j → j < b → (region i).1 ≤ j → j < (region i).2 → (test i ↔ test j)

variable {test : Nat → Bool} {region : Region} {a b i j : Nat}

theorem Stable.shrink (h : Stable test region a b) (lo : a ≤ i) (hi : j ≤ b) :
    Stable test region i j := by
  refine ⟨h.rises,?_⟩
  intro x l u
  obtain ⟨l',u',eq⟩ := h.same x (by omega) (by omega)
  exact ⟨l',u',fun y l u => eq y (by omega) (by omega)⟩

theorem result {a b : Nat} (h : Stable test region a b) (le : a ≤ b) :
    let x := (jump test region a b).1
    a ≤ x ∧ x ≤ b ∧ ∀ i, a ≤ i → i < b → (test i ↔ x ≤ i) := by
  rw [jump]
  split
  next => dsimp only;exact ⟨by omega,le,by intro;omega⟩
  next =>
    let m := a+(b-a)/2
    have lo : a ≤ m := by omega
    have hi : m < b := by omega
    obtain ⟨left,right,agree⟩ := h.same m lo hi
    dsimp only
    split
    next yes =>
      let t := min m (max a (region m).1)
      obtain ⟨p,q,eq⟩ := result (h.shrink (Nat.le_refl a) (by omega : t ≤ b)) (by omega)
      refine ⟨p,Nat.le_trans q (by omega),?_⟩
      intro i l u
      by_cases early : i < t
      · exact eq i l early
      · refine iff_of_true ?_ (Nat.le_trans q (Nat.le_of_not_gt early))
        by_cases ge : m ≤ i
        · exact h.rises _ _ ge yes
        · exact (agree i l u (by omega) (by omega)).mp yes
    next no =>
      let t := max (m+1) (min b (region m).2)
      obtain ⟨p,q,eq⟩ := result (h.shrink (by omega : a ≤ t) (Nat.le_refl b)) (by omega)
      refine ⟨Nat.le_trans (by omega) p,q,?_⟩
      intro i l u
      by_cases late : t ≤ i
      · exact eq i late u
      · refine iff_of_false (fun yes => no ?_) (fun h => late (Nat.le_trans p h))
        by_cases small : i ≤ m
        · exact h.rises _ _ small yes
        · exact (agree i l u (by omega) (by omega)).mpr yes
termination_by b-a
decreasing_by all_goals omega

theorem work (test : Nat → Bool) (region : Region) {k : Nat} (fit : b-a < 2^k) :
    (jump test region a b).2 ≤ k := by
  induction k generalizing a b with
  | zero =>
    rw [Nat.pow_zero] at fit
    rw [jump,ite_eq_left (by omega : b ≤ a)]
    exact Nat.le_refl _
  | succ k ih =>
    rw [Nat.pow_succ] at fit
    rw [jump]
    split
    · exact Nat.zero_le _
    · dsimp only;split <;> exact Nat.succ_le_succ (ih (by omega))

end RCompress.LZ.Wave.Rebase.Search

namespace RCompress.LZ.Wave.Rebase
open Bounds

def select (w hi : Nat) (ts : List Token) (menu : List Mode) (f : Fee) (budget : Nat) :=
  Search.jump (affordable ts menu f budget) (fun i => band w i (hi+1) ts)
    (required ts) (hi+1)

variable {p : Limits} {h out : Bytes} {ts : List Token} {w hi budget : Nat} {menu : List Mode}
    {f : Fee}

theorem constant (valid : Expands p h ts out) (width : ∀ m ∈ menu, m.width ≤ w) :
    Search.Stable (affordable ts menu f budget) (fun i => band w i (hi+1) ts)
      (required ts) (hi+1) := by
  constructor
  · intro i j le live
    exact (affordable_iff valid).mpr (Within.mono valid le ((affordable_iff valid).mp live))
  · intro i lo lt
    have ⟨_,left,right,_⟩ := safe (w := w) valid lo lt
    refine ⟨left,right,?_⟩
    intro j below top a b
    rw [affordable_iff valid,affordable_iff valid]
    exact preserve valid lo below ((Bounds.exact valid lo below top).mpr ⟨a,b⟩) width

theorem correct (valid : Expands p h ts out) (width : ∀ m ∈ menu, m.width ≤ w)
    (enough : required ts ≤ hi) (f : Fee) (budget : Nat) :
    let ans := select w hi ts menu f budget
    required ts ≤ ans.1 ∧ ans.1 ≤ hi+1 ∧
    ∀ i, i ≤ hi → (Within ts menu f budget i ↔ ans.1 ≤ i) := by
  obtain ⟨lo,top,exactAt⟩ := Search.result
    (constant (f := f) (budget := budget) valid width) (Nat.le_succ_of_le enough)
  refine ⟨lo,top,?_⟩
  intro i le
  by_cases low : required ts ≤ i
  · rw [← affordable_iff valid]
    exact exactAt i low (Nat.lt_succ_of_le le)
  · exact iff_of_false (fun ⟨_,ok,_⟩ => low ok.required_le)
      (fun hit => low (Nat.le_trans lo hit))

theorem calls {k : Nat} (fit : hi+1-required ts < 2^k) :
    (select w hi ts menu f budget).2 ≤ k := Search.work _ _ fit

end RCompress.LZ.Wave.Rebase

namespace RCompress.LZ.Wave.Rebase.Search

def twoWide : Region := fun i => if 9 ≤ i ∧ i < 11 then (9,11) else (i,i+1)

theorem extra :
    let ok := fun i => decide (5 ≤ i)
    Stable ok twoWide 0 20 ∧ first ok 0 20 = (5,4) ∧ jump ok twoWide 0 20 = (5,5) := by
  dsimp only
  constructor
  · constructor
    · simp only [decide_eq_true_eq];omega
    · intro i _ _
      unfold twoWide
      split <;> simp only [decide_eq_true_eq] <;> refine ⟨by omega,by omega,?_⟩ <;> intro j <;> omega
  · decide +kernel

end RCompress.LZ.Wave.Rebase.Search
