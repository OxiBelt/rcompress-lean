import RCompress.Cost.RunPrefix

namespace RCompress.Zstd.FSE.Fields
open Wire

/-- Charge one per loop entry. The choice at a node is a two-bit
    request or an eligible, phase-preserving full-byte transition.
    A terminating group and an insufficient last read each cost one. -/
inductive Schedule : FieldCursor → Nat → Prop
  | short {c : FieldCursor} : c.read 2 = none → Schedule c 1
  | stop {c d : FieldCursor} {x : Nat} : c.read 2 = some (x,d) → x < 3 → Schedule c 1
  | pair {c d : FieldCursor} {n : Nat} :
      c.read 2 = some (3,d) → Schedule d n → Schedule c (n+1)
  | byte {c d : FieldCursor} {n : Nat} :
      burst c = some d → Schedule d n → Schedule c (n+1)

variable {c d : FieldCursor} {n : Nat}

theorem firstPair (hit : c.read 2 = some (3,d)) : visits c = visits d+1 := by
  rw [visits,hit];rfl

theorem savedEach (ok : Schedule c n) : visits c ≤ n + 3*potential c := by
  induction ok with
  | short hit => rw [visits,hit];exact Nat.le_add_right ..
  | stop hit lt =>
    rw [visits,hit]
    simp only [lt,↓reduceIte];omega
  | pair hit _ ih => rw [firstPair hit];have := shrinks hit;omega
  | byte hit _ ih => rw [adds 4 (covers hit).1,paid hit];omega

theorem counted (c : FieldCursor) :
    (count c).full = potential c ∧ Schedule c (count c).iterations := by
  rw [count];split
  next d hit =>
    have ih := counted d
    refine ⟨?_,?_⟩
    · dsimp only;rw [paid hit,ih.1]
    · simpa only [Tally.iterations,Nat.add_assoc] using (Schedule.byte hit ih.2)
  next no =>
    have empty := unavailable.mp no
    cases read : c.read 2 with
    | none => exact ⟨empty.symm,.short read⟩
    | some pair =>
      obtain ⟨x,d⟩ := pair
      dsimp only;split
      next lt => exact ⟨empty.symm,.stop read lt⟩
      next high =>
        have := (FieldCursor.form read).1
        have eq : x = 3 := by omega
        subst x
        have ih := counted d
        have unavailable := (shrinks read)
        exact ⟨show (count d).full = potential c by omega,by
          have step := Schedule.pair read ih.2
          rw [show (Tally.mk ((count d).single+1) (count d).full).iterations =
            (count d).iterations+1 by simp only [Tally.iterations];omega]
          exact step⟩
termination_by c.stream.length
decreasing_by
  · apply faster;assumption
  · apply less;assumption

theorem least (c : FieldCursor) :
    Schedule c (count c).iterations ∧ ∀ n, Schedule c n → (count c).iterations ≤ n := by
  refine ⟨(counted c).2,fun n ok => ?_⟩
  have lower := savedEach ok
  have exact := saving c
  dsimp only at exact
  rw [(counted c).1] at exact;omega

end RCompress.Zstd.FSE.Fields
