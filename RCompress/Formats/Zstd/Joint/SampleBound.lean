import RCompress.Formats.Zstd.Joint.FeasibleMaximum

namespace RCompress.Zstd.Joined.Stored.Compact.Context
open Box

structure Bill where
  probes : Nat
  tests : Nat
  retained : Nat
  triples : Nat
  deriving Repr, Inhabited, BEq

def passes (i : Nat) (t : Table) (l : Peak) :=
  (t.cs.filter fun c => decide (0 < c.pos ∧ l.pos+3*c.pos ≤ i)).length +
  (t.ps.filter fun p => decide (p.pos < l.pos)).length

/-- Potential cost of materializing all projections, before short circuits.
    Tests and retained entries count both filtered lists. -/
def bill (i : Nat) (t : Table) : Bill :=
  ⟨t.ls.length+t.cs.length+t.ps.length,
   t.ls.length*(t.cs.length+t.ps.length),
   (t.ls.map (passes i t)).sum,
   t.ls.length*t.cs.length*t.ps.length⟩

theorem limited (i : Nat) (t : Table) :
    (bill i t).retained ≤ (bill i t).tests := by
  have each (l : Peak) : passes i t l ≤ t.cs.length+t.ps.length :=
    Nat.add_le_add (List.length_filter_le ..) (List.length_filter_le ..)
  simp only [bill]
  generalize t.ls = ls
  induction ls with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    have := each x
    omega

theorem limits (u : Bool) (i : Nat) (x y : Ledger) :
    let h := bill i (cache u i x y)
    h.probes ≤ 81 ∧ h.tests ≤ 380 ∧ h.retained ≤ h.tests ∧ h.triples ≤ 1095 := by
  obtain ⟨a,b,c,d⟩ := elements u i x y
  exact ⟨d,Nat.mul_le_mul a (Nat.add_le_add b c),limited ..,Nat.mul_le_mul (Nat.mul_le_mul a b) c⟩

def measured (u : Bool) (i : Nat) (x y : Ledger) :=
  if accept u i x y && decide (4 ≤ i) then bill i (cache u i x y) else ⟨0,0,0,0⟩

theorem provision (u : Bool) (i : Nat) (x y : Ledger) :
    let paid := measured u i x y
    paid.probes + paid.tests ≤ 461 ∧ paid.retained ≤ 380 := by
  obtain ⟨a,b,c,_⟩ := limits u i x y
  simp only [measured]
  split
  · omega
  · decide

end RCompress.Zstd.Joined.Stored.Compact.Context
