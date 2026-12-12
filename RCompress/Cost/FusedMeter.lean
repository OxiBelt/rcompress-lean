import RCompress.Cost.PriceCounts

/-! Recover the cost of the original scan without replaying every comparison.
    The observation and the observer have distinct work profiles. -/
namespace RCompress.LZ.RunEnds

variable {a : Buffer} {i j n : Nat} {r : Nat → Nat}

theorem equal_start (inRun : n < count a i) : a[i+n]? = a[i]? := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have eq := (covers.mp inRun).2 n (Nat.lt_succ_self n)
    rw [show i+(n+1) = i+1+n by omega,← eq,ih (by omega)]

def common (a : Buffer) (r : Nat → Nat) (i j u : Nat) :=
  if a[i]? = a[j]? then min u (min (r i) (r j)) else 0

theorem common_ok (ok : ∀ x, r x = count a x) (i j u : Nat) :
    common a r i j u ≤ u ∧ Agrees a i j (common a r i j u) := by
  simp only [common,ok]
  split
  next same =>
    refine ⟨Nat.min_le_left ..,?_⟩
    intro k lt
    rw [equal_start (show k < count a i by omega),same,equal_start (show k < count a j by omega)]
  next => simp [Agrees]

def jump (a : Buffer) (r : Nat → Nat) (i j u : Nat) :=
  let k := common a r i j u
  compareLoop a (i+k) (j+k) k (u-k)

theorem jump_eq (ok : ∀ x, r x = count a x) (i j u : Nat) :
    jump a r i j u = compareAt a i j u :=
  continue_eq (common_ok ok i j u).1 (common_ok ok i j u).2

def tally (a : Buffer) (r : Nat → Nat) (i j k u : Nat) : Nat × Nat :=
  if u ≤ k then (0,0)
  else if a[i+k]? = a[j+k]? then
    let n := jump a r i j u
    if k < n then (n,min u (n+1)) else (0,min u (n+1) + 1)
  else (0,1)

theorem tally_eq (ok : ∀ x, r x = count a x) (i j k u : Nat) :
    tally a r i j k u = (longer a i j k u, probes a i j k u) := by
  rw [tally,probe_profile,check_count,jump_eq ok,compare_eq,longer_eq,compare_eq]
  split
  next short =>
    have := (lcp_ok a i j u).1
    simp [show ¬ k < lcp a i j u by omega]
  next =>
    by_cases eq : a[i+k]? = a[j+k]?
    · simp only [eq,ne_eq,not_true_eq_false,↓reduceIte]
      split <;> rfl
    · have no : ¬ k < lcp a i j u := fun big => eq ((lcp_ok a i j u).2 k big)
      simp [eq,no]

end RCompress.LZ.RunEnds

namespace RCompress.LZ.Graph
open RunEnds HashIndex

def census (g : Graph) (r : Nat → Nat) (i prior : Nat) (acc : Work) : Nat → List Nat → Work
  | 0, _ | _, [] => acc
  | k+1,j::js =>
    let u := cap g.limits g.input i
    if u ≤ prior ∨ g.limits.window < i-j then acc
    else
      let t := if j < i then RunEnds.tally g.input r i j prior u else (0,0)
      census g r i (max t.1 prior) (acc.charge t.2 (t.1-prior)) k js

theorem census_eq (g : Graph) {r : Nat → Nat} (ok : ∀ x, r x = count g.input x)
    (i prior : Nat) (acc : Work) (depth : Nat) (js : List Nat) :
    census g r i prior acc depth js = metered g i prior acc depth js := by
  induction depth generalizing prior js acc with
  | zero => rfl
  | succ k ih =>
    cases js with
    | nil => rfl
    | cons j js =>
      simp only [census,metered]
      split
      · rfl
      next active =>
        have inside : i-j ≤ g.limits.window := by omega
        rw [ih]
        by_cases prev : j < i
        · simp only [extension,prev,inside,and_self,↓reduceIte,RunEnds.tally_eq ok]
          split
          next strict => rw [Nat.max_eq_left (Nat.le_of_lt strict)]
          next no => rw [Nat.max_eq_right (Nat.le_of_not_gt no)]
        · simp [extension,prev]

def measured (g : Graph) (r : Nat → Nat) (i : Nat) :=
  census g r i (minimum g.limits-1) {} g.depth (row g.index i)

theorem measured_eq (g : Graph) {r : Nat → Nat} (ok : ∀ x, r x = count g.input x) (i : Nat) :
    g.measured r i = g.meter i := census_eq g ok ..

end RCompress.LZ.Graph
