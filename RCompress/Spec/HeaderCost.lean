import RCompress.Cost.HeaderColumns
import RCompress.Formats.Deflate.Descriptions

/-! An absent price means the requested widths cannot be represented.
    Separate all runs by their value; a command can never mix two values. -/
namespace RCompress.Deflate.Describe.Joint
open RCompress.Deflate.Dynamic PrefixCode

abbrev Amount := Option Nat
abbrev Tariff := Nat → Nat → Amount

def plus (a b : Amount) : Amount := do return (← a) + (← b)

@[simp] theorem plus_zero (a : Amount) : plus (some 0) a = a := by
  cases a <;> simp [plus]

@[simp] theorem plus_zero_right (a : Amount) : plus a (some 0) = a := by
  cases a <;> simp [plus]

theorem plus_comm (a b : Amount) : plus a b = plus b a := by
  cases a <;> cases b <;> simp [plus,Nat.add_comm]

theorem plus_assoc (a b c : Amount) : plus (plus a b) c = plus a (plus b c) := by
  cases a <;> cases b <;> cases c <;> simp [plus,Nat.add_assoc]

theorem plus_left_comm (a b c : Amount) : plus a (plus b c) = plus b (plus a c) := by
  rw [← plus_assoc,plus_comm a b,plus_assoc]

theorem plus_some {x y : Amount} {z : Nat} :
    plus x y = some z ↔ ∃ a b, x = some a ∧ y = some b ∧ z = a+b := by
  cases x <;> cases y <;> simp [plus,eq_comm]

def total (p : Prices) (bs : List Batch) := (many p bs).map Quote.price

@[simp] theorem total_nil (p : Prices) : total p [] = some 0 := rfl

theorem total_cons (p : Prices) (b : Batch) (bs : List Batch) :
    total p (b::bs) = plus (rate p b) (total p bs) := by
  rw [total,many,rate,total]
  cases one p b <;> cases many p bs <;> rfl

def group (bs : List Batch) (w : Nat) := bs.filter (fun b => b.value == w)

def subset (p : Prices) (ws : List Nat) (bs : List Batch) :=
  total p (bs.filter fun b => ws.contains b.value)

theorem partition (p : Prices) (bs : List Batch) {w : Nat} {ws : List Nat} (unique : w ∉ ws) :
    subset p (w::ws) bs = plus (total p (group bs w)) (subset p ws bs) := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    by_cases same : b.value = w
    · simp [subset,group,same,unique,total_cons,plus_assoc] at ih ⊢
      rw [ih]
    · by_cases present : b.value ∈ ws
      · simp [subset,group,same,present,total_cons] at ih ⊢
        rw [ih,plus_left_comm]
      · simp [subset,group,same,present] at ih ⊢
        exact ih

end RCompress.Deflate.Describe.Joint
