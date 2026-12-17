import RCompress.Algorithms.Reservation.ReserveStream
import RCompress.Algorithms.TapeFront

namespace RCompress.LZ.Reservation

namespace Buffer

/-- The existing tape carries the scheduled ring as its base. The
    control object stays external while output is privately staged. -/
def stage (a : History) : Tape := ⟨a.ring,#[]⟩

def Staged (c : Control) (t : Tape) (w : Nat) (plan : List Nat) (h : Bytes) :=
  ∃ prev, Holds ⟨c,t.base⟩ w plan prev ∧ h = prev ++ t.out.toList

variable {a : History} {c : Control} {t : Tape} {w d : Nat}
    {plan : List Nat} {h : Bytes}

theorem Holds.stage (ok : Holds a w plan h) :
    Staged a.control (Buffer.stage a) w plan h :=
  ⟨h,ok,by simp [Buffer.stage]⟩

theorem Staged.tape (ok : Staged c t w plan h) : t.Holds c.bill.held h := by
  obtain ⟨prev,history,eq⟩ := ok
  exact ⟨prev,history.2,eq⟩

theorem Staged.available (ok : Staged c t w plan h) :
    min w h.length ≤ t.available ∧ t.available ≤ h.length := by
  obtain ⟨prev,history,rfl⟩ := ok
  have used : t.base.used = min w prev.length := history.size.2.2
  rw [Tape.available,used,List.length_append,Array.length_toList (xs := t.out)]
  omega

theorem Staged.can (ok : Staged c t w plan h) (safe : d ≤ w) :
    d ≤ t.available ↔ d ≤ h.length := by
  have := ok.available
  omega

theorem Staged.append (ok : Staged c t w plan h) (xs : Bytes) :
    Staged c (t.append xs) w plan (h++xs) := by
  obtain ⟨prev,history,eq⟩ := ok
  exact ⟨prev,history,by rw [Tape.out_append,eq,List.append_assoc]⟩

end Buffer

end RCompress.LZ.Reservation
