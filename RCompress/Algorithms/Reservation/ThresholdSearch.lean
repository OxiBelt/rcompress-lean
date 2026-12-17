import RCompress.Algorithms.Reservation.RegretDecision

namespace RCompress.LZ.Reservation

namespace Regret

structure Report where
  gap : Nat
  calls : Nat
  probes : Nat
  deriving DecidableEq, Repr

def Report.bill (x : Report) (amount : Nat) : Report :=
  ⟨x.gap,x.calls+1,x.probes+amount⟩

/-- Search the inclusive interval [lo,lo+span]. Its high endpoint is
    certified in advance. A singleton needs no feasibility query. -/
def bisect (f : Nat → Bool × Nat) (lo span : Nat) : Nat → Report
  | 0 => ⟨lo,0,0⟩
  | k+1 =>
    if span = 0 then ⟨lo,0,0⟩ else
      let mid := lo+span/2
      let a := f mid
      let rest := if a.1 then bisect f lo (span/2) k
        else bisect f (mid+1) (span-span/2-1) k
      rest.bill a.2

def First (f : Nat → Bool) (x : Nat) :=
  f x ∧ ∀ i, i < x → ¬f i

variable {f : Nat → Bool × Nat} {lo span k : Nat}

theorem found (mono : Rising (fun i => (f i).1)) (high : (f (lo+span)).1)
    (small : ∀ i, i < lo → ¬(f i).1) (width : span < 2^k) :
    First (fun i => (f i).1) (bisect f lo span k).gap := by
  induction k generalizing lo span with
  | zero =>
    rw [Nat.pow_zero] at width
    have z : span = 0 := by omega
    subst span
    exact ⟨high,small⟩
  | succ k ih =>
    rw [bisect]
    split
    next same =>
      subst span
      exact ⟨high,small⟩
    next positive =>
      rw [Nat.pow_succ] at width
      dsimp only
      split
      next yes => exact ih yes small (by omega)
      next no =>
        have bound : (f (lo+span/2+1+(span-span/2-1))).1 := by
          rwa [show lo+span/2+1+(span-span/2-1) = lo+span by omega]
        apply ih bound _ (by omega)
        intro i smaller ok
        exact no (mono (by omega : i ≤ lo+span/2) ok)

end Regret

end RCompress.LZ.Reservation
