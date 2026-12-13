import RCompress.Core.StageRepeat
import RCompress.Cost.PeakDelay

namespace RCompress.Brotli.Staged
open Wire Wire.Script

inductive Kind
  | category | nat | modes | book | run | bit

abbrev Val : Kind → Type
  | .category => Category
  | .nat => Nat
  | .modes => List Nat
  | .book => Code
  | .run => Nat × Nat
  | .bit => Bool

abbrev Plan := Script Val
abbrev ask (i : Kind) (g : Grammar (Val i)) := read (R := Val) (i := i) g

def width (large : Bool) := Limit.allowance (max 704 (Limit.maximum large))

theorem sizes : width false = 3592 ∧ width true = 5352 := by decide +kernel

variable {n m i : Nat} {flag : Bool} {c : Code}

theorem floor (flag : Bool) : 3592 ≤ width flag := by
  cases flag <;> simp [sizes.1,sizes.2]

theorem single {g : Grammar (Val .book)} (ok : g.Bounded (width flag)) :
    Models (width flag) 1 (ask .book g) g := read_ok ok

theorem book (pos : 0 < n) (hi : n ≤ 704) :
    Models (width flag) 1 (ask .book (prefixCode n)) (prefixCode n) := by
  apply single
  intro c xs got
  have le := Limit.prefixBound (by omega) pos c xs got
  unfold Limit.allowance at le
  have := floor flag;omega

theorem grouped (pos : 0 < n) (hi : n ≤ 704) (count : Nat) :
    Models (width flag) count (repeated (ask .book (prefixCode n)) [] count)
      (Grammar.many (prefixCode n) count) := by
  simpa only [Nat.one_mul] using (book (flag := flag) pos hi).many count

theorem few :
    Models (width flag) 1 (ask .nat small) small := by
  apply read_ok
  intro v xs accepted
  have := Limit.few (Grammar.run_append _ accepted [])
  have := floor flag
  simp only [List.append_nil,List.length_nil] at *;omega

theorem cat :
    Models (width flag) 1 (ask .category category) category := by
  apply read_ok
  intro v xs accepted
  have := (Limit.categoryRead (Grammar.run_append _ accepted [])).1
  have := floor flag
  simp only [List.append_nil,List.length_nil,Limit.categoryBits,Limit.allowance] at *;omega

theorem field (w : Nat) (hi : w ≤ 4) :
    Models (width flag) 1 (ask .nat (Grammar.field w)) (Grammar.field w) := by
  apply read_ok
  intro v xs accepted
  have := (Limit.field (Grammar.run_append _ accepted [])).2
  have := floor flag
  simp only [List.append_nil,List.length_nil] at *;omega

theorem modes (ok : n ≤ 256) :
    Models (width flag) 1 (ask .modes (Grammar.fields 2 n)) (Grammar.fields 2 n) := by
  apply read_ok
  intro v xs accepted
  obtain ⟨len,_,eq⟩ := readFields_iff.mp (Grammar.run_append _ accepted [])
  have size := congrArg List.length eq
  rw [List.length_append,List.length_append,putFields_len,len] at size
  have := floor flag;omega

theorem distances {p : Distances} (physical : p.Physical)
    (pos : 0 < p.cutoff 63) (valid : p.cutoff 63 ≤ Limit.maximum flag)
    (small : p.alphabet ≤ 1128) :
    Models (width flag) 1 (ask .book (checked (prefixCode p.alphabet) (distanceBookOK p)))
      (checked (prefixCode p.alphabet) (distanceBookOK p)) := by
  apply single
  intro c xs accepted
  have hit := Grammar.run_append _ accepted []
  rw [checked_run] at hit
  obtain ⟨⟨z,r⟩,got,tail⟩ := Option.bind_eq_some_iff.mp hit
  dsimp only at tail;split at tail
  next good =>
    cases tail
    have lim : c.Limited (p.cutoff 63) := fun _ active => (Distances.allowed_cut physical).mp
      (distanceBook_sound (prefix_limited got) good active)
    have cost := Limit.bounded (by omega) (p.in_alphabet 63) pos got lim
    rw [List.append_nil,List.length_nil] at cost
    unfold width Limit.allowance;unfold Limit.allowance at cost;omega
  next => contradiction

end RCompress.Brotli.Staged
