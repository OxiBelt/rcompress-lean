import RCompress.Formats.Brotli.Segmentation.DigitPopulation

namespace RCompress.Brotli.Segment

namespace Joint

theorem cycle : machine.layer (25+12) = machine.layer 25 := by
  rw [inverseSearch,inverseSearch];exact check.2.2.1

theorem finished : machine.through (25+12) = machine.through 18 := by
  rw [allSearch,allSearch];exact check.2.2.2

theorem repeating (n : Nat) (beyond : 25 ≤ n) :
    front n = front (25+(n-25)%12) := by
  have h := Graph.periodic cycle (n-25)
  rw [Nat.add_sub_of_le beyond,inverseSearch,inverseSearch] at h
  exact h

theorem closed (n : Nat) (beyond : 18 ≤ n) :
    cumulative n = cumulative 18 := by
  rw [← allSearch,← allSearch,Graph.total (by decide) cycle finished beyond]

theorem atLength {n : Nat} (small : n < 38) :
    (target n).length = byLength[n]?.getD 0 := by
  have h := congrArg (fun xs => xs[n]?) measured.1
  simp [small] at h
  have eq := congrArg (fun x : Option Nat => x.getD 0) h
  simp only [Option.getD_some] at eq
  exact eq

theorem atRadius {n : Nat} (small : n < 19) :
    (union n).length = byRadius[n]?.getD 0 := by
  have h := congrArg (fun xs => xs[n]?) measured.2
  simp [small] at h
  have eq := congrArg (fun x : Option Nat => x.getD 0) h
  simp only [Option.getD_some] at eq
  exact eq

theorem constant {n : Nat} (high : 25 ≤ n) : (target n).length = 4997 := by
  have h : ∀ i : Fin 12, byLength[25+i.val]?.getD 0 = 4997 := by decide +kernel
  rw [target,repeating n high,← target,atLength (by omega)]
  exact h ⟨_,Nat.mod_lt _ (by decide)⟩

theorem saturated {n : Nat} (high : 18 ≤ n) : (union n).length = 5256 := by
  rw [union,closed n high,← union,atRadius (by decide)];rfl

theorem strict :
    (target 24).length = 4996 ∧ (union 17).length = 5253 := by
  rw [atLength (by decide),atRadius (by decide)]
  decide

end Joint

end RCompress.Brotli.Segment
