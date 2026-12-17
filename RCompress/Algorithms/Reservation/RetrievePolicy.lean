import RCompress.Algorithms.Reservation.RegretFrontier

namespace RCompress.LZ.Reservation

namespace Regret

namespace Levels

namespace Trade

def retrieve (s : Shape) (v : Nat) (q : Point) :=
  if v = 0 then [] else v :: chain s q.parent

variable {p : Budget} {s : Shape} {v : Nat} {xs : List Nat} {q : Point}

theorem replayPoint (ok : Applies p s) (eff : Efficient p v xs) :
    retrieve s v (observe p v xs) = xs := by
  rw [retrieve]
  split
  next z =>
    subst v
    exact (List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero eff.1.1.height)).symm
  next pos =>
    obtain ⟨k,_,rfl⟩ := representative ok (by omega) eff
    simp only [observe,candidate,List.tail_cons,(best ok (pivot s v k)).1.1.last]

theorem read (ok : Applies p s) (member : q ∈ points s v) :
    let xs := retrieve s v q
    Efficient p v xs ∧ xs.sum = q.writes ∧ loss p v xs = q.excess := by
  obtain ⟨ys,eff,rfl⟩ := (described ok).mp member
  rw [replayPoint ok eff]
  exact ⟨eff,rfl,rfl⟩

theorem identify (ok : Applies p s) (eff : Efficient p v xs) (member : q ∈ points s v)
    (eq : xs.sum = q.writes) : xs = retrieve s v q := by
  obtain ⟨other,paid,_⟩ := read ok member
  rcases Nat.le_total (loss p v xs) (loss p v (retrieve s v q)) with le|le
  · have same := (other.2 xs eff.1 (by omega) le).2
    have uniqueX := own eff
    rw [same] at uniqueX
    exact unique uniqueX (own other)
  · have same := (eff.2 _ other.1 (by omega) le).2
    have uniqueY := own other
    rw [same] at uniqueY
    exact unique (own eff) uniqueY

end Trade

end Levels

end Regret

end RCompress.LZ.Reservation
