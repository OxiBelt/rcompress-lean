import RCompress.Algorithms.KnownSlots

namespace RCompress.Deflate.Screen.Residual.Known
open LZ

/-- Here p can be part of the encoder. The observer never requests
    a different starting position. -/
theorem minimum (p : Nat) {h : Bytes} (room : 257 ≤ h.length)
    (summarize : List Token → Nat) (report : Nat → List Token → Bool)
    (count : Nat) (capacity : ∀ ts, Valid h ts → summarize ts < count)
    (works : ∀ a b, Valid h (a++b) → report (summarize a) b = quick p (a++b)) :
    width ≤ count := by
  let idx (i : Idx) := summarize (sample p i)
  have unique (i j : Idx) (eq : idx i = idx j) : i = j := by
    have agree : Same p (rep p i) (rep p j) := by
      intro ts
      have valid (k : Idx) : Valid h (sample p k ++ canonical ts) :=
        localExpansion (List.forall_mem_append.mpr ⟨regular _,localWords ts⟩) room
      have outputs : quick p (sample p i++canonical ts) = quick p (sample p j++canonical ts) :=
        (works _ _ (valid i)).symm.trans (by unfold idx at eq;rw [eq,works _ _ (valid j)])
      simpa only [← reply_eq,contiguous,hits,rewrite] using outputs
    have same := (exactPhase (rep_ok p i).1 (rep_ok p j).1).mp agree
    rw [(rep_ok p i).2,(rep_ok p j).2] at same
    exact Fin.ext same
  exact (Numbering.numbers width (by decide)).minimum idx unique count
    (fun i => capacity _ (localExpansion (regular _) room))

theorem bits {n : Nat} (space : width ≤ 2^n) : 10 ≤ n := by
  by_cases small : n ≤ 9
  · have bound := Nat.pow_le_pow_right (n := 2) (by decide) small
    unfold width at space;omega
  · omega

end RCompress.Deflate.Screen.Residual.Known
