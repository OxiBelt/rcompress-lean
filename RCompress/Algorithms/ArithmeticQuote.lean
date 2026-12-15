import RCompress.Algorithms.NumberSearch

namespace RCompress.Deflate.Describe.Number
open RCompress.Deflate.Dynamic (Run)

def rate (p : Prices) (w : Nat) (seed : Bool) (n : Nat) :=
  (solve p w seed n).map (bill p w)

def quote (p : Prices) (w : Nat) (seed : Bool) (n : Nat) :=
  (solve p w seed n).map fun c => Quote.mk (bill p w c) (render w n c)

variable {p : Prices} {w n : Nat} {seed : Bool} {c : Counts}

theorem exact_quote (small : w < 16) (cheap : p 18 ≤ 7) (seed : Bool) (n : Nat) :
    Best p (prior w seed) (List.replicate n w) (quote p w seed n) := by
  constructor
  · intro q got
    obtain ⟨v,hit,rfl⟩ := Option.map_eq_some_iff.mp got
    obtain ⟨valid,charge⟩ := achieves small (sound hit)
    exact ⟨valid,charge.symm⟩
  · intro rs path
    obtain ⟨ok,cost⟩ := capture path
    obtain ⟨v,hit,le⟩ := minimum cheap ok
    exact ⟨_,Option.map_eq_some_iff.mpr ⟨_,hit,rfl⟩,cost ▸ le⟩

theorem agrees (small : w < 16) (cheap : p 18 ≤ 7) (seed : Bool) (n : Nat) :
    rate p w seed n = (piece p (prior w seed) w n).map Quote.price := by
  let goal := fun fee => ∃ rs, Plan p (prior w seed) (List.replicate n w) rs ∧ cost p rs = fee
  have identical {q : Option Quote} (best : Best p (prior w seed) (List.replicate n w) q) :
      Zeros.Minimum goal (q.map Quote.price) := by
    constructor
    · intro x got
      obtain ⟨v,hit,rfl⟩ := Option.map_eq_some_iff.mp got
      obtain ⟨ok,cost⟩ := best.sound _ hit
      exact ⟨_,ok,cost.symm⟩
    · rintro _ ⟨rs,path,rfl⟩
      obtain ⟨v,hit,lower⟩ := best.cover _ path
      exact ⟨_,Option.map_eq_some_iff.mpr ⟨_,hit,rfl⟩,lower⟩
  have eq := (identical (exact_quote small cheap seed n)).unique
    (identical (piece_best p (prior w seed) w n))
  simpa [quote,rate,Function.comp_def] using eq

end RCompress.Deflate.Describe.Number
