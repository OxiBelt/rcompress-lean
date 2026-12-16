import RCompress.Formats.Deflate.Learned.LearnedSeven

namespace RCompress.Deflate.Learned
open LZ Wave Wave.Joint
variable {b : Model} {r : Request} {dom : Domain} {p q : Price}

def WinsAfter (p q : Price) :=
  p.1 < q.1 ∧ q.1-p.1 ≤ 7 ∧ (roundPrice q).1 = (roundPrice p).1 ∧ q.2 < p.2

theorem loss_iff (best : Project.Minimal (BitPrice b r dom) p) :
    ¬ Project.Minimal (BytePrice b r dom) (roundPrice p) ↔
      ∃ q, BitPrice b r dom q ∧ WinsAfter p q := by
  constructor
  · intro lost
    apply Classical.byContradiction
    intro no
    apply lost
    refine ⟨rounded.mpr ⟨_,best.1,rfl⟩,?_⟩
    intro x valid le
    obtain ⟨z,yes,rfl⟩ := rounded.mp valid
    by_cases low : z.1 ≤ p.1
    · rw [best.2 z yes ⟨low,le.2⟩]
    · have high := le.1
      have same : (roundPrice z).1 = (roundPrice p).1 := by
        simp only [roundPrice] at *
        omega
      by_cases fewer : z.2 < p.2
      · exact (no ⟨z,yes,by omega,Seven.ceiling same.symm,same,fewer⟩).elim
      · exact Prod.ext same (Nat.le_antisymm le.2 (Nat.le_of_not_gt fewer))
  · rintro ⟨z,yes,_,_,same,less⟩ efficient
    have le : Under (roundPrice z) (roundPrice p) :=
      ⟨Nat.le_of_eq same,Nat.le_of_lt less⟩
    have eq := efficient.2 _ (rounded.mpr ⟨_,yes,rfl⟩) le
    have contradiction := congrArg Prod.snd eq
    exact (Nat.ne_of_lt less) contradiction

end RCompress.Deflate.Learned
