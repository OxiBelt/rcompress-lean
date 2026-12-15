import RCompress.Algorithms.Waves.TwoSamples

namespace RCompress.LZ.Wave.Direct.Shape

variable {w cap n d e i : Nat}

theorem valid (wide : 0 < w) (pos : 0 < d) (lo : 0 < i) (hi : i ≤ w) (cap n : Nat) :
    0 < (act w cap n d i).used ∧ (act w cap n d i).used ≤ w := by
  have live : Active w (Shortcut.copy cap d n) := by
    intro x mem
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp mem
    exact Nat.lt_min.mpr ⟨wide,Nat.lt_of_lt_of_le pos (Shortcut.admissible pos cap j).2.1⟩
  rw [act,Period.transfer_eq _ _ wide pos (show 0 < (Carry.mk 0 i).used from lo)]
  exact bounded live _ lo hi

theorem Dominates.profile (le : Dominates w cap n d e) (one : 0 < d) (two : 0 < e)
    {z : Back} (ok : Back.Good w z) :
    Back.Better (Back.copy w cap d n z) (Back.copy w cap e n z) := by
  rw [Back.exact (Back.copy_good ok ..) (Back.copy_good ok ..)]
  intro i l r
  rw [Back.copy_value ok l one,Back.copy_value ok l two]
  exact (le i l r).suffix z

def NoLoss (w cap n d e : Nat) :=
  ∀ i, 0 < i → i ≤ w → ∀ k, k ≤ w →
    (scan w (act w cap n d i) (testWord k)).issued ≤
    (scan w (act w cap n e i) (testWord k)).issued

theorem literal (wide : 0 < w) (one : 0 < d) :
    NoLoss w cap n d e ↔ Dominates w cap n d e := by
  constructor
  · intro all i l r
    exact (distinguish (valid wide one l r cap n).2).mpr (all i l r)
  · intro ok i l r
    exact (distinguish (valid wide one l r cap n).2).mp (ok i l r)

theorem strongest (wide : 0 < w) (one : 0 < d) (two : 0 < e) :
    Dominates w cap n d e ↔ ∀ z, Back.Good w z →
      Back.Better (Back.copy w cap d n z) (Back.copy w cap e n z) := by
  constructor
  · exact fun ok _ good => ok.profile one two good
  · intro all
    rw [← literal wide one]
    intro i l r k _
    let z := Back.summarize w (testWord k)
    have active : Active w (testWord k) := by
      intro x hit
      rw [(List.mem_replicate.mp hit).2]
      exact wide
    have ok : Back.Good w z := Back.good wide _
    have eq := (all z ok).compare ⟨0,i⟩
    rw [Back.copy_value ok l one,Back.copy_value ok l two] at eq
    rw [← Back.read wide active (valid wide one l r cap n).1,
        ← Back.read wide active (valid wide two l r cap n).1]
    exact eq

end RCompress.LZ.Wave.Direct.Shape
