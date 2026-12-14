import RCompress.Algorithms.CheapScan

namespace RCompress.Deflate.Screen
open LZ

def start : Nat → Nat
  | 0 => 0
  | n+1 => start n + (3*n+1)

def Meter.cell (m : Meter) := start m.n + (m.sum-7*m.n)
def Meter.slot (m : Meter) := 8*m.cell + m.phase

def Meter.Fits (m : Meter) := 7*m.n ≤ m.sum ∧ m.sum ≤ 10*m.n ∧ m.phase < 8

theorem room (pos : Nat) (ts : List Token) : (measure pos ts).Fits := by
  have := indicator ts
  simp only [Meter.Fits,measure];omega

theorem separates {n m : Nat} (lt : n < m) : start n + 3*n < start m := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [start]
    by_cases same : n = m
    · subst n;omega
    · have := ih (by omega);omega

variable {s t : Meter}

theorem boundedSlot (ok : s.Fits) (length : s.n ≤ 12) : s.slot < 1976 := by
  have le := separates (show s.n < 13 by omega)
  rw [show start 13 = 247 from by decide] at le
  unfold Meter.Fits at ok
  unfold Meter.slot Meter.cell;omega

theorem index (a : s.Fits) (b : t.Fits) (same : s.slot = t.slot) : s = t := by
  have count : s.n = t.n := by
    unfold Meter.slot Meter.cell at same
    unfold Meter.Fits at a b
    rcases Nat.lt_trichotomy s.n t.n with l|e|r
    · have := separates l;omega
    · exact e
    · have := separates r;omega
  cases s;cases t
  simp only [Meter.slot,Meter.cell,Meter.Fits,Meter.mk.injEq] at *
  subst_vars
  omega

end RCompress.Deflate.Screen
