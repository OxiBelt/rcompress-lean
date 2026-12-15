import RCompress.Algorithms.RunExpansion

namespace RCompress.Deflate.Describe.Number
open RCompress.Deflate.Dynamic

variable {p : Prices} {w n v k : Nat} {seed : Bool} {c : Counts}

theorem construct (small : w < 16) (ok : Legal p w seed n c) (fuel : c.calls = k) :
    Plan p (prior w seed) (List.replicate n w) (expand w k n c) ∧
      tally (expand w k n c) = c := by
  induction k generalizing seed n c with
  | zero =>
    have cap := (compressed ok).2
    rw [fuel] at cap
    have z : n = 0 := by omega
    subst n
    rw [empty ok]
    exact ⟨.empty _,rfl⟩
  | succ k ih =>
    have step := choose small ok (by omega)
    obtain ⟨legal,same,length,valid,recovers,decreases⟩ := step
    obtain ⟨good,found⟩ := ih valid (by omega)
    rw [expand]
    refine ⟨build_one (available_iff.mpr ⟨legal,same,length⟩) good,?_⟩
    exact (congrArg (increment (peel w n c).1.symbol) found).trans recovers

theorem achieves (small : w < 16) (ok : Legal p w seed n c) :
    Plan p (prior w seed) (List.replicate n w) (render w n c) ∧
      cost p (render w n c) = bill p w c := by
  obtain ⟨plan,eq⟩ := construct small ok rfl
  exact ⟨plan,by rw [render,← (capture plan).2,eq]⟩

theorem exact (small : w < 16) :
    (∃ rs, Plan p (prior w seed) (List.replicate n w) rs ∧ cost p rs = v) ↔
      ∃ c, Legal p w seed n c ∧ bill p w c = v := by
  constructor
  · rintro ⟨_,plan,rfl⟩;exact ⟨_,capture plan⟩
  · rintro ⟨_,ok,rfl⟩;exact ⟨_,achieves small ok⟩

end RCompress.Deflate.Describe.Number
