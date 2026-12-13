import RCompress.Spec.ScheduleJoin

namespace RCompress.Brotli.Encode.Optimal.Burst
open Cache

/-- All pushes past the third see the same four copies of the head. -/
inductive Count where
  | zero | one | two | many
  deriving Repr, BEq, DecidableEq, Inhabited

def Count.succ : Count → Count
  | .zero => .one
  | .one => .two
  | .two | .many => .many

def hop (i : Slot) : Slot := ⟨i.val/2,by omega⟩

def exitAt (i : Slot) : Count → Slot
  | .zero => i
  | .one => hop i
  | .two => hop (hop i)
  | .many => 0

theorem absorbed (i : Slot) : hop (hop (hop i)) = 0 := by revert i;decide +kernel

theorem through (i : Slot) (t : Count) : exitAt i t.succ = exitAt (hop i) t := by
  cases t <;> first | rfl | exact (absorbed i).symm

theorem pushed (r : Recent) (i : Slot) {code : Nat} (nz : code ≠ 0) :
    (view r i).record code r.last = view r (hop i) := by
  have change := Cache.shifted r r.last i
  rw [Recent.record,ite_eq_right nz]
  simpa only [move,push,Nat.zero_add,hop,↓reduceIte] using change

def plus (x y : Option Nat) : Option Nat := do return (← x) + (← y)

theorem plus_iff {x y : Option Nat} {n : Nat} :
    plus x y = some n ↔ ∃ a b, x = some a ∧ y = some b ∧ n = a+b := by
  cases x <;> cases y <;> simp [plus,eq_comm]

abbrev Toll := Slot → Option Nat

def excess (p : Toll) : Count → Option Nat
  | .many => p 0
  | _ => some 0

def rent (p : Toll) (i : Slot) : Count → Option Nat
  | .zero => some 0
  | .one => p i
  | .two => plus (p i) (p (hop i))
  | .many => plus (p i) (plus (p (hop i)) (p (hop (hop i))))

theorem assoc (a b c : Option Nat) : plus (plus a b) c = plus a (plus b c) := by
  cases a <;> cases b <;> cases c <;> simp [plus,Nat.add_assoc]

/-- Move the distance charge at the first push into the last free
    position, paying saturated price for an overflow. -/
theorem roll (p : Toll) (i : Slot) (t : Count) :
    plus (p i) (rent p (hop i) t) = plus (rent p i t.succ) (excess p t) := by
  have e (x : Option Nat) : plus x (some 0) = x := by cases x <;> rfl
  cases t <;> simp [rent,excess,Count.succ,e,assoc,absorbed]

end RCompress.Brotli.Encode.Optimal.Burst
