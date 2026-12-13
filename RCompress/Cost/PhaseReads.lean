import RCompress.Spec.PullSchedule

namespace RCompress.Brotli.Rolling.Reads

/-- Lanes whose source lies in the first t positions of the
    chronological period of length d. -/
def below (d t n : Nat) := (List.range n).countP fun i => decide (i%d < t)

def tally (d t n : Nat) := n/d*t + min t (n%d)

theorem count {d t : Nat} (pos : 0 < d) (fit : t ≤ d) (n : Nat) :
    below d t n = tally d t n := by
  induction n with
  | zero => simp [below,tally]
  | succ n ih =>
    rw [below,List.range_succ,List.countP_append,← below,ih,List.countP_singleton,tally,tally,Nat.succ_div]
    simp only [decide_eq_true_eq,Nat.dvd_iff_mod_eq_zero]
    rw [← Nat.mod_add_mod]
    have small := Nat.mod_lt n pos
    by_cases eq : n%d+1 = d
    · rw [eq,Nat.mod_self,ite_eq_left rfl,Nat.add_mul,Nat.one_mul];split <;> omega
    · rw [Nat.mod_eq_of_lt (by omega : n%d+1 < d),ite_eq_right (by omega : n%d+1 ≠ 0),
        Nat.add_zero]
      split <;> omega

/-- Split the fixed source into a dictionary part, the ring part and
    bytes previously staged before the copy started. -/
def requests (a : Snapshot) (n : Nat) :=
  let edge := a.period-a.history.out.size
  let dict := tally a.period a.external n
  let nonlocal := tally a.period (max edge a.external) n
  (dict,nonlocal-dict,n-nonlocal)

def dictionary (a : Snapshot) (i : Nat) := decide (i%a.period < a.external)

def ring (a : Snapshot) (i : Nat) :=
  !(dictionary a i) && a.history.out.size < a.period-i%a.period

def staged (a : Snapshot) (i : Nat) :=
  !(dictionary a i) && a.period-i%a.period ≤ a.history.out.size

theorem decomposition (a : Snapshot) (n : Nat) (pos : 0 < a.period) :
    requests a n = ((List.range n).countP (dictionary a),
      (List.range n).countP (ring a),(List.range n).countP (staged a)) := by
  let line := max (a.period-a.history.out.size) a.external
  have fit : a.external ≤ a.period := Nat.le_add_right _ _
  have le : line ≤ a.period := by unfold line;omega
  have sums : ∀ k, below a.period line k = below a.period a.external k +
      (List.range k).countP (ring a) ∧
      below a.period line k + (List.range k).countP (staged a) = k := by
    intro k
    induction k with
    | zero => simp [below]
    | succ k ih =>
      simp only [below,List.range_succ,List.countP_append,List.countP_singleton,
        decide_eq_true_eq] at ih ⊢
      have one : ring a k = true ↔ k%a.period ≥ a.external ∧
          a.history.out.size < a.period-k%a.period := by simp [ring,dictionary]
      have two : staged a k = true ↔ k%a.period ≥ a.external ∧
          a.period-k%a.period ≤ a.history.out.size := by simp [staged,dictionary]
      simp only [one,two]
      unfold line at *
      repeat' first | omega | split
  have h := sums n
  rw [count pos le,count pos fit] at h
  simp only [requests]
  change _ = (below a.period a.external n,_,_)
  rw [count pos fit]
  exact Prod.ext rfl (Prod.ext (by dsimp;unfold line at h;omega) (by dsimp;unfold line at h;omega))

end RCompress.Brotli.Rolling.Reads
