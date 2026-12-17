import RCompress.Formats.Brotli.Snapshots.PeakReads
import RCompress.Formats.Brotli.Snapshots.LinearColumns

namespace RCompress.Brotli.Snapshots
open Segment Segment.Lane

namespace Ordinal

namespace Peak

theorem translated {f g : State → Nat} {rs : List State} {inc : Nat}
    (pos : 0 < rs.length) (h : ∀ r ∈ rs, f r = g r + inc) :
    maximum f rs = maximum g rs + inc := by
  obtain ⟨r,hr,eq⟩ := attained f pos
  obtain ⟨s,hs,eq'⟩ := attained g pos
  have a := upper g hr
  have b := upper f hs
  rw [h r hr] at eq
  rw [h s hs] at b
  omega

def Shifted (side : Side) (period inc n : Nat) :=
  ∀ q, Valid q → peak side (n+period) q = peak side n q + inc

theorem propagate {side : Side} {period inc n : Nat} (h : Shifted side period inc n)
    (mature : 3 ≤ n) : Shifted side period inc (n+1) := by
  intro q ok
  rw [show n+1+period = n+period+1 by omega,equation side _ ok,equation side _ ok,
    steady (by omega : 3 ≤ n+period) ok,steady mature ok]
  apply translated (branch 3 q).1
  intro r mem
  simp only [choice,h r (reachable ok mem),Nat.add_assoc]

theorem onward {side : Side} {period inc k : Nat} (seed : Shifted side period inc k)
    (enough : 3 ≤ k) {n : Nat} (ge : k ≤ n) : Shifted side period inc n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases eq : k = n+1
    · rwa [←eq]
    exact propagate (ih (by omega)) (by omega)

theorem seed {side : Side} {period inc n : Nat}
    (agree : ∀ i : Fin 12, peak side (n+period) (state i.val) =
      peak side n (state i.val)+inc) : Shifted side period inc n := by
  intro q ok
  have h := agree ⟨slot q,(fits ok).1⟩
  simpa only [(fits ok).2] using h

theorem one {n : Nat} (h : 4 ≤ n) : Shifted .decoder 1 2 n := by
  apply onward (k := 4) _ (by decide) h
  apply seed
  decide +kernel

theorem three {n : Nat} (h : 6 ≤ n) : Shifted .encoder 3 5 n := by
  apply onward (k := 6) _ (by decide) h
  apply seed
  decide +kernel

end Peak

end Ordinal

end RCompress.Brotli.Snapshots
