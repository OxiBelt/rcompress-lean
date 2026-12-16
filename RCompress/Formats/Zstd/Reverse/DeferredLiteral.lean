import RCompress.Formats.Zstd.Reverse.DeferredEntry

namespace RCompress.Zstd.Backward.Deferred

def Entry.literal (x : Entry) : Entry :=
  if x.prior = .zero then {x with positive := true} else x

theorem Entry.lit (x : Entry) (r : Repeats) (l : Nat) :
    x.literal.pay r l = x.pay r (l+1) := by
  by_cases zero : x.prior = .zero
  · rw [x.binary r (l+1) 1 (by omega)]
    simp [literal,pay,value,literals,zero]
  · simp only [literal,zero,ite_false]
    exact irrelevant zero r l _

theorem Entry.twice (x : Entry) : x.literal.literal = x.literal := by
  unfold literal
  split <;> simp [*]

theorem Entry.parts (x : Entry) :
    x.literal.prior = x.prior ∧ x.literal.target = x.target ∧
    x.literal.last = x.last ∧ x.literal.Valid = x.Valid := by
  unfold literal
  split <;> exact ⟨rfl,rfl,rfl,rfl⟩

abbrev Pending := List Entry

def due (xs : Pending) (r : Repeats) (l : Nat) :=
  (xs.map fun x => x.pay r l).sum

def literal (xs : Pending) := xs.map Entry.literal

def runLiterals (xs : Pending) (n : Nat) := if n = 0 then xs else literal xs

theorem step (xs : Pending) (r : Repeats) (l : Nat) :
    due (literal xs) r l = due xs r (l+1) := by
  simp [due,literal,List.map_map,Function.comp_def,Entry.lit]

theorem idempotent (xs : Pending) : literal (literal xs) = literal xs := by
  simp [literal,List.map_map,Function.comp_def,Entry.twice]

theorem many (xs : Pending) (r : Repeats) (l n : Nat) :
    due (runLiterals xs n) r l = due xs r (l+n) := by
  unfold runLiterals
  split
  next zero => simp [zero]
  next pos =>
    rw [step,due,due]
    apply congrArg List.sum
    exact List.map_congr_left (fun x _ => x.binary r _ _ (by omega))

theorem length (xs : Pending) (n : Nat) : (runLiterals xs n).length = xs.length := by
  unfold runLiterals
  split <;> simp [literal]

end RCompress.Zstd.Backward.Deferred
