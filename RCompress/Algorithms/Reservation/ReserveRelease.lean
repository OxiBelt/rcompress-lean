import RCompress.Algorithms.Reservation.ReserveMatch

namespace RCompress.LZ.Reservation

namespace Buffer

/-- Commit only the current packet. The byte loop grows the ring
    according to the same schedule used for uninterrupted delivery. -/
def commit (c : Control) (t : Tape) : History :=
  Buffer.load ⟨c,t.base⟩ t.out.toList

variable {c : Control} {t : Tape} {w : Nat} {h : Bytes} {plan : List Nat}

theorem Staged.commit (ok : Staged c t w plan h) :
    Holds (Buffer.commit c t) w plan h := by
  obtain ⟨prev,base,rfl⟩ := ok
  exact base.load _

theorem release (a : History) (xs : Bytes) :
    commit a.control ((stage a).append xs) = Buffer.load a xs := by
  rw [commit,Tape.out_append]
  simp [stage,Tape.append]

theorem packetCuts (a : History) (u v : Bytes) :
    let first := commit a.control ((stage a).append u)
    commit first.control ((stage first).append v) =
      commit a.control ((stage a).append (u++v)) := by
  dsimp only
  rw [release,release,release,Buffer.split]

def process (p : Limits) (t : Tape) (left : Nat) : List Token → Except Fault (Tape × Nat)
  | [] => .ok (t,left)
  | tok::rest =>
    if tok.size ≤ left then
      match step p t tok with
      | none => .error .invalid
      | some next => process p next (left-tok.size) rest
    else .error .outputLimit

def expected (t : Tape) : Except Fault (Bytes × LZ.State) → Except Fault (Tape × Nat)
  | .error e => .error e
  | .ok (xs,s) => .ok (t.append xs,s.left)

end Buffer

end RCompress.LZ.Reservation
