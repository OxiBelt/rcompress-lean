import RCompress.Algorithms.Reservation.ReverseSlice

namespace RCompress.LZ.Reservation

namespace Marks

namespace Wide

def batch (b : Words) (high n : Nat) (l : Latch) (acc : Nat) : Nat → Nat × Latch
  | 0 => (acc,l)
  | k+1 =>
    let z := peel b high n l
    batch b z.low z.left z.latch (acc+z.count) k

def count (b : Words) (high n : Nat) (l : Latch) :=
  batch b high n l 0 (blocks high n)

variable {b : Words} {high n k : Nat} {l : Latch}

theorem batchEq (ok : Holds b high l) (inside : n ≤ high) (fuel : blocks high n = k)
    (acc : Nat) :
    let a := batch b high n l acc k
    a.1 = acc+hits b (high-n) n ∧ Holds b (high-n) a.2 ∧
      a.2.loads+(high-n)/64 = l.loads+high/64 ∧ a.2.counts = l.counts+k := by
  induction k generalizing l high n acc with
  | zero =>
    have zero : n = 0 := by
      rcases Nat.eq_zero_or_pos n with z|live
      · exact z
      rw [splitCount live inside] at fuel
      omega
    subst n
    simp [batch,hits,ok]
  | succ k ih =>
    have live : 0 < n := Nat.pos_of_ne_zero fun z => by simp [z,blocks] at fuel
    have cut := peelEq ok live inside
    have next : blocks (peel b high n l).low (peel b high n l).left = k :=
      Nat.succ.inj ((splitCount live inside).symm.trans fuel)
    have rest := ih cut.held cut.inside next (acc+(peel b high n l).count)
    dsimp only at rest
    rw [cut.beginAt] at rest
    rw [batch]
    dsimp only
    rw [cut.answer]
    have meter := cut.budget
    have charge := cut.cost
    exact ⟨by omega,rest.2.1,by omega,by omega⟩

theorem countEq (ok : Holds b high l) (inside : n ≤ high) :
    let a := count b high n l
    a.1 = hits b (high-n) n ∧ Holds b (high-n) a.2 ∧
      a.2.loads+(high-n)/64 = l.loads+high/64 ∧
      a.2.counts = l.counts+blocks high n := by
  simpa only [count,Nat.zero_add] using batchEq ok inside rfl 0

end Wide

end Marks

end RCompress.LZ.Reservation
