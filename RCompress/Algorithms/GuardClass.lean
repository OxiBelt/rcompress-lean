import RCompress.Algorithms.GuardForm

namespace RCompress.Deflate.Screen.Residual
open LZ

def Variable (s : Meter) := s.sum ≤ 87 ∧ s.sum ≤ 7*s.n+17
def Bonus (s : Meter) := s.n ≤ 8 ∧ 10*s.n ≤ s.sum+9
def Stopping (s : Meter) := s.n ≤ 9 ∧ s.sum ≤ 88

instance (s : Meter) : Decidable (Variable s) := by unfold Variable;infer_instance
instance (s : Meter) : Decidable (Bonus s) := by unfold Bonus;infer_instance
instance (s : Meter) : Decidable (Stopping s) := by unfold Stopping;infer_instance

inductive Key where
  | dead
  | last (remaining : Nat) (hasLiteral : Bool)
  | regular (bill phase : Nat)
  | short (n bill phase : Nat)
  deriving Repr, BEq, DecidableEq

def key (s : Meter) :=
  if Variable s then
    if Bonus s then Key.short s.n s.sum s.phase else Key.regular s.sum s.phase
  else
    if Stopping s then Key.last (9-s.n) (decide (s.sum < 10*s.n)) else Key.dead

def Key.predict (k : Key) (ts : List Token) (pos : Nat) : Bool :=
  match k with
  | .dead => false
  | .last n lit => ts.length < n || (ts.length == n && (lit || ts.any isLit))
  | .regular a r => decide (a+total false ts ≤ 80+((r+delta ts)%8+pos)%8)
  | .short n a r => check (n+ts.length) (a+total false ts) ((r+delta ts)%8+pos)

variable {s t : Meter}

theorem independent (ok : Form s) (off : ¬ Variable s) (ts : List Token) (pos : Nat) :
    reply (consume s ts) pos = decide (Stopping (consume s ts)) := by
  have low := ok.low
  have h := indicator ts
  rw [joined ok.small]
  apply Bool.eq_iff_iff.mpr
  simp only [reply,check,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]
  unfold Stopping Variable at *
  dsimp only
  omega

theorem represents (ok : Form s) (ts : List Token) (pos : Nat) :
    (key s).predict ts pos = reply (consume s ts) pos := by
  have h := indicator ts
  have hi := ok.high
  have gap := ok.gap
  have low := ok.low
  rw [key]
  split
  next live =>
    rw [joined ok.small]
    split
    next => rfl
    next no =>
      apply Bool.eq_iff_iff.mpr
      simp only [Key.predict,reply,check,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]
      unfold Variable at live
      unfold Bonus at no;omega
  next off =>
    rw [independent ok off,joined ok.small]
    split
    next present =>
      apply Bool.eq_iff_iff.mpr
      simp only [Key.predict,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq]
      unfold Stopping at *
      dsimp only
      cases e : ts.any isLit <;> simp [e] at h ⊢ <;> omega
    next no =>
      apply Bool.eq_iff_iff.mpr
      simp only [Key.predict,Bool.false_eq_true,decide_eq_true_eq,false_iff]
      unfold Stopping at *
      dsimp only;omega

theorem sound (a : Form s) (b : Form t) (eq : key s = key t) : Matches s t := by
  intro ts pos
  rw [← represents a,← represents b,eq]

end RCompress.Deflate.Screen.Residual
