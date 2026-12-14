import RCompress.Pipeline.DrainBulk

namespace RCompress.Wire.Writer

/-- Each move inserts one positive-width intact field. Between moves
    the writer may emit complete bytes and keep the residual bits. -/
inductive Schedule : Nat → Nat → Nat → Prop where
  | endAt (q : Nat) : Schedule q 0 0
  | next {q n c w : Nat} : 0 < w → q+w ≤ 64 →
      Schedule ((q+w)%8) n c → Schedule q (w+n) (c+1)

theorem lower {q n count : Nat} (ok : Schedule q n count) : loads q n ≤ count := by
  induction ok with
  | endAt => simp [loads]
  | @next q n count w large fits tail ih =>
    unfold loads at *
    split at ih <;> split <;> omega

theorem feasible {q n : Nat} (phase : q < 8) : Schedule q n (loads q n) := by
  by_cases z : n = 0
  · rw [z];exact .endAt q
  have pos : 0 < n := by omega
  let w := min n (64-q)
  have fits : q+w ≤ 64 := by unfold w;omega
  have nz : 0 < w := by unfold w;omega
  have step := Schedule.next nz fits (feasible (n := n-(64-q)) (q := (q+w)%8)
    (Nat.mod_lt _ (by decide)))
  rw [costStep phase pos,Nat.add_comm 1]
  rwa [show w+(n-(64-q)) = n by unfold w;omega] at step
termination_by n
decreasing_by omega

theorem optimal {s : Writer} (ok : Limited 64 s) (xs : Bits) :
    Schedule s.phase xs.length (bulk s xs).2 ∧
      ∀ m, Schedule s.phase xs.length m → (bulk s xs).2 ≤ m := by
  rw [(bulk_ok ok xs 0).2.2,Nat.zero_add]
  exact ⟨feasible (Nat.mod_lt _ (by decide)),fun _ h => lower h⟩

theorem fixedStride {w : Nat} :
    (∀ q, q < 8 → q+w ≤ 64) ↔ w ≤ 57 :=
  ⟨fun h => by have := h 7 (by decide);omega,fun _ _ _ => by omega⟩

theorem noExtra {q n : Nat} (small : q < 8) :
    loads q n ≤ (n+56)/57 := by unfold loads;split <;> omega

theorem ratio (k : Nat) : loads 0 (64*57*k) = 57*k ∧ (64*57*k+56)/57 = 64*k := by
  simp only [loads,Nat.mul_assoc];split <;> omega

end RCompress.Wire.Writer
