import RCompress.Pipeline.PackedRefill
import RCompress.Pipeline.TapeStream

namespace RCompress.LZ.Tape

theorem run_append (e : Engine) (p : Limits) (s : Tape) (k : Nat) (xs ys : List Token) :
    run e p s k (xs++ys) = match run e p s k xs with
    | .error err => .error err
    | .ok (next,budget) => run e p next budget ys := by
  induction xs generalizing s k with
  | nil => rfl
  | cons x xs ih =>
    rw [List.cons_append]
    conv => lhs;rw [run]
    conv => rhs;rw [run]
    split
    · cases issue e p s x with
      | none => rfl
      | some t => exact ih _ _
    · rfl

end RCompress.LZ.Tape

namespace RCompress.LZ.Flow
open Wire

inductive Failure where
  | syntaxError
  | badHistory
  | outputLimit
  deriving Repr, BEq, DecidableEq

def failed : Fault → Failure
  | .invalid => .badHistory
  | .outputLimit => .outputLimit

structure Context (σ : Type) where
  cursor : Machine.Cursor σ
  tape : Tape
  left : Nat

inductive Stage (σ : Type) where
  | error (why : Failure)
  | more (s : Context σ)
  | done (result : Tape) (left : Nat) (suffix : Bytes)

variable {σ : Type}

def classify (m : Machine σ Token) (batch : Machine.Batch σ Token)
    (t : Tape) (k : Nat) : Stage σ :=
  if m.done batch.state then .done t k (byteTail batch.rest)
  else if batch.rest.length < m.bound batch.state then
    .more ⟨⟨batch.state,batch.rest⟩,t,k⟩
  else .error .syntaxError

/-- Replay even a partial batch before deciding whether the remaining
    syntax is irrecoverable. This preserves the earliest failed token. -/
def applyBatch (m : Machine σ Token) (e : Tape.Engine) (p : Limits) (s : Context σ)
    (v : Machine.Batch σ Token) : Stage σ :=
  match Tape.run e p s.tape s.left v.output with
  | .error err => .error (failed err)
  | .ok (t,k) => classify m v t k

def ideal (m : Machine σ Token) (e : Tape.Engine) (p : Limits) (s : Context σ) (xs : Bytes) :=
  applyBatch m e p s (m.drain s.cursor.state (s.cursor.pending ++ unpack xs))

def follow (next : Context σ → Bytes → Stage σ) (xs : Bytes) : Stage σ → Stage σ
  | .error err => .error err
  | .more c => next c xs
  | .done t k tail => .done t k (tail++xs)

variable {m : Machine σ Token} {p : Limits} {s : Context σ} {e : Tape.Engine}

theorem classify_prepend (m : Machine σ Token) (v : Machine.Batch σ Token)
    (ts : List Token) (t : Tape) (k : Nat) :
    classify m (Machine.Batch.prepend ts v) t k = classify m v t k := rfl

theorem ideal_append (m : Machine σ Token) (e : Tape.Engine) (p : Limits) (s : Context σ)
    (xs ys : Bytes) :
    ideal m e p s (xs++ys) = follow (ideal m e p) ys (ideal m e p s xs) := by
  let v := m.drain s.cursor.state (s.cursor.pending ++ unpack xs)
  have stop : m.read v.state v.rest = none := (m.drained ..).1
  rw [ideal,unpack_append,← List.append_assoc,Machine.concatenated]
  change applyBatch m e p s (Machine.Batch.prepend v.output
    (m.drain v.state (v.rest++unpack ys))) = follow _ ys (applyBatch m e p s v)
  simp only [applyBatch,Machine.Batch.prepend,Tape.run_append]
  cases hit : Tape.run e p s.tape s.left v.output with
  | error => rfl
  | ok res =>
    obtain ⟨t,k⟩ := res
    dsimp only
    by_cases done : m.done v.state = true
    · rw [Machine.no_read (Machine.terminal done _)]
      simp [Tape.run,classify,done,follow,Machine.tail_append]
    by_cases live : v.rest.length < m.bound v.state
    · conv => rhs;rw [classify,ite_eq_right done,ite_eq_left live,follow]
      rfl
    · have full := Machine.blocked stop (Nat.le_of_not_gt live) (unpack ys)
      have bad : m.bound v.state ≤ v.rest.length := by omega
      rw [Machine.no_read full]
      simp [Tape.run,classify,done,follow,live]
      omega

end RCompress.LZ.Flow
