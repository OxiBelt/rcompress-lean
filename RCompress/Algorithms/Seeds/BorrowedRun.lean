import RCompress.Algorithms.Seeds.BorrowedIssue

namespace RCompress.LZ.Seed

variable {s : Tape} {prior h : Bytes} {p : Limits} {e : Tape.Engine}

theorem result (ok : s.Staged p.window prior h) (cap : Capable e) (k : Nat)
    (ts : List Token) :
    Tape.run e p s k ts = Tape.project s (feed p (start p h k) ts) := by
  induction ts generalizing s k h with
  | nil => simp [Tape.run,feed,Tape.project,start]
  | cons t ts ih =>
    rw [Tape.run,issueEq ok cap,feed]
    by_cases room : t.size ≤ k
    · rw [ite_eq_left room]
      cases next : step? p h t with
      | none => simp [advance,start,room,Tape.reduced,next,chain,Tape.project]
      | some x =>
        have step : advance p (start p h k) t = .ok (x,start p (h++x) (k-t.size)) := by
          simp [advance,start,room,Tape.reduced,next,retain_append]
        rw [step,chain,Option.map_some]
        dsimp only
        rw [ih (ok.append x)]
        cases feed p (start p (h++x) (k-t.size)) ts with
        | error => rfl
        | ok res =>
          obtain ⟨ys,state⟩ := res
          simp [Tape.project,Tape.append_append]
    · simp [room,advance,start,chain,Tape.project]

theorem fault {k : Nat} {ts : List Token} {f : Fault}
    (ok : s.Staged p.window prior h) (cap : Capable e) :
    Tape.run e p s k ts = .error f ↔ feed p (start p h k) ts = .error f := by
  rw [result ok cap]
  cases feed p (start p h k) ts with
  | error => simp [Tape.project]
  | ok z => obtain ⟨_,_⟩ := z;simp [Tape.project]

end RCompress.LZ.Seed
