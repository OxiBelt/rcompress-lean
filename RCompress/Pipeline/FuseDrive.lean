import RCompress.Pipeline.ReplayBridge

namespace RCompress.LZ.Flow
open Wire
variable {σ : Type}

def packed (m : Machine σ Token) (e : Tape.Engine) (p : Limits) (s : Context σ) (xs : Bytes) :=
  let held := Machine.store s.cursor
  applyBatch m e p s (m.drain held.state (held.extend xs).bits)

def execute (m : Machine σ Token) (e : Tape.Engine) (p : Limits) (width : Nat)
    (s : Context σ) (xs : Bytes) : Stage σ :=
  if xs = [] then .more s
  else
    let n := Machine.amount width s.cursor
    match packed m e p s (xs.take n) with
    | .error why => .error why
    | .done t k tail => .done t k (tail++xs.drop n)
    | .more next => execute m e p width next (xs.drop n)
termination_by xs.length
decreasing_by apply Machine.advances;assumption

variable {m : Machine σ Token} {e : Tape.Engine} {p : Limits} {s u : Context σ} {xs : Bytes}

theorem packed_eq (m : Machine σ Token) (e : Tape.Engine) (p : Limits)
    (s : Context σ) (xs : Bytes) : packed m e p s xs = ideal m e p s xs := by
  simp [packed,Machine.store,Machine.Packed.extend,Reservoir.join_bits,ideal]

theorem waiting (ok : ideal m e p s xs = .more u) :
    m.Ready u.cursor ∧ ∃ tokens, m.reference s.cursor xs = .more tokens u.cursor ∧
      Tape.run e p s.tape s.left tokens = .ok (u.tape,u.left) := by
  rw [ideal,applyBatch] at ok
  split at ok
  · contradiction
  next t k got =>
    rw [classify] at ok
    split at ok
    · contradiction
    next open_ =>
      split at ok
      next small =>
        cases ok
        let v := m.drain s.cursor.state (s.cursor.pending ++ unpack xs)
        have hit : m.reference s.cursor xs = .more v.output ⟨v.state,v.rest⟩ := by
          rw [Machine.reference,Machine.finish,ite_eq_right open_,ite_eq_left small]
        exact ⟨Machine.waiting hit,_,hit,got⟩
      next => contradiction

theorem empty (e : Tape.Engine) (p : Limits) (ok : m.Ready s.cursor) :
    ideal m e p s [] = .more s := by
  simp [ideal,Machine.no_read ok.2.1,applyBatch,Tape.run,classify,ok.1,ok.2.2]

theorem execute_eq (m : Machine σ Token) (e : Tape.Engine) (p : Limits) (width : Nat)
    (s : Context σ) (xs : Bytes) (ok : m.Ready s.cursor) :
    execute m e p width s xs = ideal m e p s xs := by
  rw [execute]
  split
  next nil => subst xs;exact (empty e p ok).symm
  next more =>
    let n := Machine.amount width s.cursor
    have eq := ideal_append m e p s (xs.take n) (xs.drop n)
    rw [List.take_append_drop] at eq
    dsimp only;rw [packed_eq,eq]
    cases h : ideal m e p s (xs.take (Machine.amount width s.cursor)) with
    | error => rfl
    | done => rfl
    | more next => exact execute_eq m e p width next (xs.drop n) (waiting h).1
termination_by xs.length
decreasing_by apply Machine.advances;assumption

end RCompress.LZ.Flow
