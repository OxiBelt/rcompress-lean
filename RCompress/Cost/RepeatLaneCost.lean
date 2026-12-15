import RCompress.Spec.RepeatLane

namespace RCompress.Deflate.Describe.Number

variable {p : Prices} {w n : Nat} {seed : Bool} {z : Line.Pick} {l : Lane}

theorem used_fee {k a : Nat} (ok : k = 0 ∨ 0 < a) (extra : Nat) :
    k * fullFee a extra = k * (a+extra) := by
  rcases ok with rfl|pos
  · simp
  · rw [fullFee,ite_eq_right (Nat.ne_of_gt pos)]

theorem price (ok : Legal p w seed n (l.join z)) :
    bill p w (l.join z) = bill p w l.base + Line.charge (l.row p w n) z := by
  cases l with
  | mk base flag =>
    cases flag with
    | false =>
      have active : z.repeats = 0 ∨ 0 < p 16 := by
        have := ok.2.2.2.2.2.1
        simp only [Lane.join,Bool.false_eq_true,↓reduceIte] at this;omega
      simp only [bill,Lane.join,Lane.row,Line.charge,Bool.false_eq_true,↓reduceIte,
        Nat.add_mul,used_fee active]
      omega
    | true =>
      have active : z.repeats = 0 ∨ 0 < p 17 := by
        have := ok.2.2.2.2.2.2.1
        simp only [Lane.join,↓reduceIte] at this;omega
      simp only [bill,Lane.join,Lane.row,Line.charge,↓reduceIte,Nat.add_mul,used_fee active]
      omega

theorem lane_min (start : Start l w seed n) (ok : Legal p w seed n (l.join z)) :
    Legal p w seed n (l.solve p w n) ∧ bill p w (l.solve p w n) ≤ bill p w (l.join z) := by
  have best := Line.best (wide ..) (ordered ..) (extract ok)
  have valid := replace start ok best.1
  exact ⟨valid,by rw [Lane.solve,price valid,price ok];exact Nat.add_le_add_left best.2 _⟩

end RCompress.Deflate.Describe.Number
