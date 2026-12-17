import RCompress.Algorithms.Reservation.ReservePrice

namespace RCompress.LZ.Reservation

namespace Buffer

variable {p : Limits} {q : Budget} {h out : Bytes} {plan : List Nat}
    {a b : History} {ts : List Token} {credit left : Nat}

theorem roundTrip (ord : Steps p.window plan) (code : Expands p h ts out)
    (enough : out.length ≤ credit) :
    packet p (Buffer.start plan h) credit ts =
      .ok (out,Buffer.start plan (h++out),credit-out.length) := by
  rw [complete (started ord _)]
  exact ⟨code,enough,Buffer.split _ _ _,rfl⟩

theorem literals (ord : Steps p.window plan) (h xs : Bytes) :
    packet p (Buffer.start plan h) xs.length (xs.map Token.lit) =
      .ok (xs,Buffer.start plan (h++xs),0) := by
  simpa using roundTrip ord (LZ.literals p h xs) (Nat.le_refl _)

theorem metered (priced : Valid q p.window plan) (ok : Holds a p.window plan h)
    (run : packet p a credit ts = .ok (out,b,left)) :
    let n := min p.window (h.length+out.length)
    b.ring.used = n ∧ b.ring.cells.size = (atDemand n plan).held ∧
    b.control.bill = atDemand n plan ∧
    (n = 0 ∧ b.control.bill = empty ∨ 0 < n ∧ b.control.bill.within (q.cap n)) := by
  have after := (state ok run).1
  intro n
  have eq : min p.window (h++out).length = n := by simp [n]
  have charge := after.charge
  rw [eq] at charge
  have fields := after.size
  rw [eq] at fields
  refine ⟨fields.2.2,by rw [fields.1,charge],charge,?_⟩
  rcases Nat.eq_zero_or_pos n with z|pos
  · exact Or.inl ⟨z,by rw [charge,z,zero]⟩
  · exact Or.inr ⟨pos,by rw [charge];exact priced.2 n pos (Nat.min_le_left ..)⟩

end Buffer

end RCompress.LZ.Reservation
