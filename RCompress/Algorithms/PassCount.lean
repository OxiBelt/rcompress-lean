import RCompress.Algorithms.GuardTable

namespace RCompress.Deflate.Screen.Residual
open LZ

/-- A phase query is membership in a final interval of the
    rotated eight-element set. -/
def weight (s : Meter) :=
  if Stopping s then 8 else min 8 (88-s.sum)

def accept (weight phase pos : Nat) := decide (8 ≤ weight+(phase+pos)%8)

theorem capped (s : Meter) : weight s ≤ 8 := by unfold weight;split <;> omega

theorem spectrum (s : Meter) (pos : Nat) :
    reply s pos = accept (weight s) s.phase pos := by
  apply Bool.eq_iff_iff.mpr
  simp only [reply,check,accept,decide_eq_true_eq,Bool.or_eq_true,Bool.and_eq_true]
  unfold weight Stopping;split <;> omega

theorem intervalCount {n r : Nat} (small : n ≤ 8) (cap : r < 8) :
    (List.range 8).countP (accept n r) = n := by
  have finite : (List.range 9).all (fun w => (List.range 8).all fun p =>
      decide ((List.range 8).countP (accept w p) = w)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp
    (List.all_eq_true.mp finite _ (List.mem_range.mpr (by omega : n < 9))) r (List.mem_range.mpr cap))

theorem population {s : Meter} (h : Form s) :
    (List.range 8).countP (reply s) = weight s := by
  rw [show reply s = accept (weight s) s.phase by funext i;exact spectrum s i]
  exact intervalCount (capped _) h.small

def CountEq (s t : Meter) := ∀ ts, weight (consume s ts) = weight (consume t ts)

def Key.erase : Key → Key
  | .short n a _ => .short n a 0
  | .regular a _ => .regular a 0
  | .last n flag => .last n flag
  | .dead => .dead

def classOf (s : Meter) := (key s).erase

theorem countOK {s t : Meter} (a : Form s) (b : Form t) (eq : classOf s = classOf t) :
    CountEq s t := by
  intro ts
  have h := indicator ts
  have lo := a.low
  have hi := a.high
  have gap := a.gap
  have low := b.low
  have high := b.high
  have miss := b.gap
  rw [joined a.small,joined b.small]
  unfold classOf key at eq
  simp only [weight,Stopping]
  split at eq
  next v =>
    split at eq
    next short =>
      split at eq
      next w =>
        split at eq <;> simp [Key.erase] at eq
        simp [eq]
      next => split at eq <;> contradiction
    next long =>
      split at eq
      next w =>
        split at eq
        next => contradiction
        next other =>
          simp [Key.erase] at eq
          unfold Variable Bonus at *
          repeat' first | omega | split
      next => split at eq <;> contradiction
  next off =>
    split at eq
    next p =>
      split at eq
      next => split at eq <;> contradiction
      next off2 =>
        split at eq
        next q =>
          simp only [Key.erase,Key.last.injEq,decide_eq_decide] at eq
          unfold Variable Stopping at *
          cases e : ts.any isLit <;> simp [e] at h <;>
            repeat' first | omega | split
        next => contradiction
    next miss1 =>
      split at eq
      next => split at eq <;> contradiction
      next off2 =>
        split at eq
        next => contradiction
        next miss2 =>
          unfold Variable Stopping at *
          repeat' first | omega | split

end RCompress.Deflate.Screen.Residual
