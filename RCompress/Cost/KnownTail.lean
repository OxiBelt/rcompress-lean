import RCompress.Cost.KnownCopy

namespace RCompress.Deflate.Screen.Residual.Known
open LZ

def horizon (s : Meter) := max 1 (10-s.n)
def has (s : Meter) := decide (9 ≤ s.n ∨ s.sum < 10*s.n)
def allowance (s : Meter) (p : Nat) :=
  let r := (s.phase+p)%8
  if s.sum+7*horizon s ≤ 80+r then 8-r else 0

def extra (ts : List Token) := total false ts - 7*ts.length

variable {s : Meter} {p : Nat} {ts : List Token}

theorem narrow (low : ¬strong s) :
    5 ≤ s.n ∨ 10*s.n < s.sum := by
  rw [criteria] at low;omega

theorem window (ok : Form s) (low : ¬strong s) :
    1 ≤ horizon s ∧ horizon s ≤ 5 ∧ 10 ≤ s.n+horizon s ∧ 85 ≤ s.sum+7*horizon s := by
  have := ok.high
  have := narrow low
  rw [criteria] at low
  unfold horizon;omega

theorem cheap (small : extra ts < 3) : delta ts%8 = extra ts := by
  have pure := (legal first ts).pure
  rw [joined first.small] at pure
  have h := (indicator ts).1
  simp only [start,Nat.zero_add] at pure
  unfold extra at *;omega

theorem bound (ok : Form s) (low : ¬strong s) (p : Nat) : allowance s p ≤ 3 := by
  have := window ok low
  simp only [allowance];split <;> omega

theorem miss (ok : Form s) (off : reply s p = false) (ts : List Token) :
    reply (consume s ts) p = false := by
  have hi := ok.high
  have h := indicator ts
  cases ts with
  | nil => exact off
  | cons t ts =>
    rw [joined ok.small]
    apply Bool.eq_false_iff.mpr
    have bad : ¬reply s p = true := Bool.eq_false_iff.mp off
    simp only [ne_eq,reply,check,Bool.or_eq_true,Bool.and_eq_true,
      decide_eq_true_eq,List.length_cons] at h bad ⊢
    omega

theorem previous (ok : Form s) (hit : reply s p)
    (early : ts.length < horizon s) :
    reply (consume s ts) p = true ↔ ts.length+1 < horizon s ∨ has s ∨ ts.any isLit := by
  have hi := ok.high
  have gap := ok.gap
  have price := indicator ts
  rw [joined ok.small]
  simp only [reply,check,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,has] at hit ⊢
  unfold horizon at *
  by_cases nil : ts = []
  · subst ts
    simp only [total,List.length_nil,List.map_nil,List.sum_nil,Nat.add_zero,
      delta,Bellman.sum,List.any_nil]
    have := ok.small
    omega
  · have live := List.length_pos_iff.mpr nil
    cases flag : ts.any isLit <;> simp [flag] at price ⊢ <;> omega

theorem border (ok : Form s) (low : ¬strong s) (atEnd : ts.length = horizon s) :
    reply (consume s ts) p = true ↔ extra ts < allowance s p := by
  have h := indicator ts
  have width := window ok low
  have le := bound ok low p
  rw [joined ok.small]
  simp only [reply,check,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]
  by_cases few : extra ts < 3
  · have := cheap few
    unfold extra at *
    simp only [allowance]
    split <;> omega
  · unfold extra at few ⊢;omega

theorem late (ok : Form s) (low : ¬strong s) (p : Nat) (over : horizon s < ts.length) :
    reply (consume s ts) p = false := by
  have h := indicator ts
  have width := window ok low
  rw [joined ok.small]
  apply Bool.eq_false_iff.mpr
  simp only [ne_eq,reply,check,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]
  omega

end RCompress.Deflate.Screen.Residual.Known
