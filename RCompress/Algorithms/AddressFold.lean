import RCompress.Cost.AddressClasses

namespace RCompress.Brotli.Resize

def accumulate (a : Window) (state : Nat) : List Site → Nat
  | [] => state
  | s :: ss =>
    if state+1 = count a then state
    else accumulate a (max state (label a (need s))) ss

def inspect (a : Window) := accumulate a 0

variable {shared : Bool} {a : Window} {ss : List Site} {state : Nat}

theorem value (ok : a.Valid shared) (enough : state < count a) (ss : List Site) :
    accumulate a state ss = max state (label a (bound ss)) := by
  induction ss generalizing state with
  | nil =>
    have hi := range ok
    change state = max state (label a 0)
    rw [label,show exponent 0 = 10 by decide]
    omega
  | cons s ss ih =>
    rw [accumulate]
    split
    next stop =>
      have := room ok (bound (s::ss))
      omega
    next =>
      have lt := room ok (need s)
      rw [ih (by omega),bound,combine,Nat.max_assoc]

theorem inspect_eq (ok : a.Valid shared) (ss : List Site) :
    inspect a ss = label a (bound ss) := by
  rw [inspect,value ok (extent ok).1,Nat.zero_max]

theorem append_eq (ok : a.Valid shared) (xs ys : List Site) :
    inspect a (xs ++ ys) = max (inspect a xs) (inspect a ys) := by
  simp only [inspect_eq ok,merge]

theorem halt (ok : a.Valid shared) :
    (∀ tail, inspect a (ss ++ tail) = inspect a ss) ↔ inspect a ss + 1 = count a := by
  have upper : inspect a ss < count a := by rw [inspect_eq ok]; exact room ok _
  constructor
  · intro fixed
    have probe := fixed (singleton a (count a-1))
    have pos := (extent ok).1
    rw [append_eq ok,inspect_eq ok (singleton ..),realize ok (by omega)] at probe
    omega
  · intro full tail
    have cap : inspect a tail < count a := by rw [inspect_eq ok]; exact room ok _
    rw [append_eq ok,Nat.max_eq_left (by omega)]

theorem decode_floor (ok : a.Valid shared) (n : Nat) :
    min a.bits (10+label a n) = (lower a n).bits := by
  have := range ok
  have lo : 10 ≤ exponent n := Nat.le_max_left ..
  unfold label lower
  simp only
  rcases Nat.le_total a.size n with left | right
  · rw [Nat.min_eq_left left,retract ok]
    have x := mono left
    rw [retract ok] at x
    omega
  · rw [Nat.min_eq_right right]
    have x := (exponent_iff ok).mpr right
    omega

theorem bits (ok : a.Valid shared) :
    inspect a ss < 2^(if a.large then 6 else 4) := by
  have small : inspect a ss < count a := by rw [inspect_eq ok]; exact room ok _
  have := (extent ok).2
  cases h : a.large <;> simp [h] at this ⊢ <;> omega

end RCompress.Brotli.Resize
