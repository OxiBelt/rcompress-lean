import RCompress.Algorithms.Reservation.ReserveStage

namespace RCompress.LZ.Reservation

namespace Buffer

def step (p : Limits) (t : Tape) : Token → Option Tape
  | .lit x => some (t.add x)
  | .copy d n =>
    if Range p d n ∧ 0 < d ∧ d ≤ t.available then some (t.copy d n)
    else none

variable {p : Limits} {c : Control} {plan : List Nat} {t : Tape} {h : Bytes}

theorem Staged.step (ok : Staged c t p.window plan h) (tok : Token) :
    Buffer.step p t tok = (step? p h tok).map t.append := by
  cases tok with
  | lit x =>
    simp [Buffer.step,step?,Tape.append_cons]
  | copy d n =>
    rw [Buffer.step,step?]
    by_cases legal : Range p d n
    · simp only [ok.can legal.1]
      split
      next yes =>
        have paid := (ok.can legal.1).mpr yes.2.2
        have eq := ok.tape.copy paid [] n
        simpa only [Option.map_some,List.nil_append] using congrArg some eq
      next => rfl
    · simp [legal]

theorem stepSuffix (p : Limits) (h : Bytes) (tok : Token) :
    step? p (retain p.window h) tok = step? p h tok := by
  cases eq : step? p h tok with
  | some ys => exact step_iff.mpr (step_retain.mpr (step_iff.mp eq))
  | none =>
    cases old : step? p (retain p.window h) tok with
    | none => rfl
    | some ys =>
      have same := step_iff.mpr (step_retain.mp (step_iff.mp old))
      rw [eq] at same
      contradiction

end Buffer

end RCompress.LZ.Reservation
