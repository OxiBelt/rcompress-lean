import RCompress.Algorithms.Reservation.ReserveRelease

namespace RCompress.LZ.Reservation

namespace Buffer

variable {p : Limits} {c : Control} {t : Tape} {h : Bytes} {plan : List Nat}

theorem Staged.run (ok : Staged c t p.window plan h) (credit : Nat) (ts : List Token) :
    process p t credit ts = expected t (LZ.feed p (LZ.start p h credit) ts) := by
  induction ts generalizing t h credit with
  | nil => simp [process,expected,feed,LZ.start]
  | cons tok rest ih =>
    rw [process,feed,advance]
    simp only [LZ.start,stepSuffix]
    by_cases funds : tok.size ≤ credit
    · rw [ite_eq_left funds,ite_eq_left funds,ok.step]
      cases step : step? p h tok with
      | none => rfl
      | some xs =>
        simp only [Option.map_some,LZ.chain,retain_append]
        rw [ih (ok.append xs)]
        unfold LZ.start
        cases tail : feed p _ rest with
        | error e => rfl
        | ok pair =>
          obtain ⟨ys,s⟩ := pair
          simp [expected,Tape.append_append]
    · rw [ite_eq_right funds,ite_eq_right funds]
      rfl

def packet (p : Limits) (a : History) (credit : Nat) (ts : List Token) :
    Except Fault (Bytes × History × Nat) :=
  match process p (stage a) credit ts with
  | .error e => .error e
  | .ok (out,left) => .ok (out.out.toList,commit a.control out,left)

def project (a : History) : Except Fault (Bytes × LZ.State) → Except Fault (Bytes × History × Nat)
  | .error e => .error e
  | .ok (xs,s) => .ok (xs,Buffer.load a xs,s.left)

theorem packetEq {a : History} (ok : Holds a p.window plan h)
    (credit : Nat) (ts : List Token) :
    packet p a credit ts = project a (feed p (LZ.start p h credit) ts) := by
  rw [packet,ok.stage.run]
  cases feed p (LZ.start p h credit) ts with
  | error => rfl
  | ok pair =>
    obtain ⟨xs,s⟩ := pair
    simp only [expected,project,release,Tape.out_append]
    simp [stage]

end Buffer

end RCompress.LZ.Reservation
