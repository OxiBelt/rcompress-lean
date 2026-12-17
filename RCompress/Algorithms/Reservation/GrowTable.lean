import RCompress.Algorithms.Reservation.CarryIndex

namespace RCompress.LZ.Reservation

namespace Plan

def fill (p : Budget) (s : State) : Nat → Except Failure State
  | 0 => .ok s
  | k+1 =>
    match step p s with
    | .ok t => fill p t k
    | .error f => .error f

def build (p : Budget) (v : Nat) := fill p root v

def Reached (p : Budget) (goal : Nat) : Except Failure State → Prop
  | .ok t => Good p t ∧ t.rows.size = goal
  | .error f => Blocked p f ∧ f.atSize < goal

variable {p : Budget} {s : State} {v : Nat}

theorem filling (ok : Good p s) (n : Nat) :
    Reached p (s.rows.size+n) (fill p s n) := by
  induction n generalizing s with
  | zero => exact ⟨ok,rfl⟩
  | succ n ih =>
    rw [fill]
    cases hit : step p s with
    | error f =>
      obtain ⟨bad,eq⟩ := stopped ok hit
      exact ⟨bad,by omega⟩
    | ok t =>
      obtain ⟨valid,eq⟩ := continued ok hit
      rw [show s.rows.size+n.succ = t.rows.size+n by omega]
      exact ih valid

theorem construction (p : Budget) (v : Nat) :
    Reached p (v+1) (build p v) := by
  have r := filling (rootGood p) v
  rwa [show root.rows.size = 1 by rfl,Nat.add_comm] at r

/-- Increasing the horizon can reuse a successful prefix exactly. -/
theorem resume (p : Budget) (s : State) (m n : Nat) :
    fill p s (m+n) = (fill p s m).bind (fun t => fill p t n) := by
  induction m generalizing s with
  | zero => rw [Nat.zero_add,fill];rfl
  | succ m ih =>
    simp only [Nat.succ_add,fill]
    cases step p s with
    | error f => rfl
    | ok t => exact ih t

end Plan

end RCompress.LZ.Reservation
