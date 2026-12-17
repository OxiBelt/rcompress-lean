import RCompress.Algorithms.Checkpoint.ResidualCut

namespace RCompress.LZ.Checkpoint
open Credit

def span (n r : Nat) (ts : List Token) :=
  max (Credit.bill ts).seed (min n (residual r ts))

variable {p : Limits} {h g x : Bytes} {ts : List Token} {r : Nat}

theorem floorLength (ok : Expands p h ts x) (eq : observe p r h ts = observe p r g ts) :
    span h.length r ts ≤ g.length := by
  obtain ⟨⟨a,_⟩,b⟩ := (required ok r g).mp eq
  have n := congrArg List.length b
  rw [retain_length,retain_length] at n
  unfold span
  omega

theorem shortest (ok : Expands p h ts x) (r q : Nat) :
    observe p r h ts = observe p r (retain q h) ts ↔ span h.length r ts ≤ q := by
  constructor
  · intro eq
    have le := floorLength ok eq
    rw [retain_length] at le
    omega
  · intro le
    rw [outcome ok]
    unfold span at le
    constructor
    · apply renew ok p rfl rfl (possible.mp ⟨_,ok⟩).2.2
      exact (shrink (by omega) _).symm
    · by_cases long : residual r ts ≤ q
      · exact (shrink long _).symm
      · rw [show retain q h = h by simp [retain,Nat.sub_eq_zero_of_le (by omega : h.length ≤ q)]]

theorem attainedSpan (ok : Expands p h ts x) (r : Nat) :
    ∃ g, observe p r h ts = observe p r g ts ∧ g.length = span h.length r ts := by
  have enough := (possible.mp ⟨_,ok⟩).2.1
  refine ⟨retain (span h.length r ts) h,(shortest ok r _).mpr (Nat.le_refl _),?_⟩
  rw [retain_length,span]
  omega

end RCompress.LZ.Checkpoint
