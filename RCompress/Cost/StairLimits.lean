import RCompress.Cost.StairOptimal

namespace RCompress.Marginal

/-- Each pair gives a word length and the largest admissible
    budget for the exact one-word value summary. -/
def examples : List (Nat × Nat) :=
  [(8,4),(16,15),(24,44),(32,117),(40,300),(48,762),
   (64,4862),(96,196197),(128,7910339)]

theorem cases_ok : examples.all fun p =>
    decide (capacity p.2 < 2^p.1 ∧ 5*(p.2+6) < 2^p.1 ∧
      2^p.1 < capacity (p.2+1)) := by decide +kernel

theorem certified {w cap : Nat} (ok : (w,cap) ∈ examples) (k : Nat) :
    (bits k ≤ w ↔ k ≤ cap) ∧
      (∀ n ≤ cap, ∀ d < 6,
        (n+d+1)*(Stair.small n d/(d+1)) < 2^w ∧
        (n+d+1)*(Stair.small n d%(d+1)) < 2^w ∧
        Stair.scaled (n+d+1) (Stair.small n d) (d+1) < 2^w) := by
  obtain ⟨size,room,next⟩ := of_decide_eq_true (List.all_eq_true.mp cases_ok _ ok)
  exact ⟨maxCap (Nat.le_of_lt size) next k,
    fun _ n _ d => Stair.fits size room n d⟩

theorem intermediate :
    2^64 ≤ (4862+5+1)*Stair.volume 4862 5 ∧
    Stair.small 4862 6 = 18426048264474788224 ∧ 2^64 < Stair.small 4863 6 :=
  by decide +kernel

theorem quotientFit (cap : Nat) :
    capacity cap * 720 = (cap+6)*(cap+5)*(cap+4)*(cap+3)*(cap+2)*(cap+1) :=
  Stair.closed cap

end RCompress.Marginal
