import RCompress.Algorithms.Reservation.ReserveReplay
import RCompress.Algorithms.Reservation.ReserveLookup

namespace RCompress.LZ.Reservation

namespace Buffer

variable {p : Limits} {h out : Bytes} {plan : List Nat}
    {a b : History} {ts : List Token} {credit left : Nat} {e : Fault}

theorem complete (ok : Holds a p.window plan h) :
    packet p a credit ts = .ok (out,b,left) ↔
      Expands p h ts out ∧ out.length ≤ credit ∧
      b = Buffer.load a out ∧ left = credit-out.length := by
  rw [packetEq ok]
  constructor
  · intro hit
    cases run : feed p (LZ.start p h credit) ts with
    | error => rw [run,project] at hit;contradiction
    | ok pair =>
      obtain ⟨xs,t⟩ := pair
      obtain ⟨valid,budget,eq⟩ := feed_iff.mp run
      rw [run,project] at hit
      cases hit
      exact ⟨valid,budget,rfl,by rw [eq];rfl⟩
  · rintro ⟨valid,budget,rfl,rfl⟩
    rw [feed_iff.mpr ⟨valid,budget,rfl⟩,project]
    rfl

theorem wrong (ok : Holds a p.window plan h) :
    packet p a credit ts = .error e ↔ feed p (LZ.start p h credit) ts = .error e := by
  rw [packetEq ok]
  cases feed p (LZ.start p h credit) ts with
  | error f => simp [project]
  | ok pair => obtain ⟨xs,s⟩ := pair;simp [project]

theorem state (ok : Holds a p.window plan h)
    (hit : packet p a credit ts = .ok (out,b,left)) :
    Holds b p.window plan (h++out) ∧ out.length+left = credit ∧
    b.ring.cells.size ≤ p.window ∧ b.ring.retained = retain p.window (h++out) := by
  obtain ⟨_,le,eq,rfl⟩ := (complete ok).mp hit
  subst b
  have done := ok.load out
  exact ⟨done,by omega,done.size.2.1,done.retained⟩

end Buffer

end RCompress.LZ.Reservation
