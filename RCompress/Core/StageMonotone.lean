import RCompress.Core.StageDrive

namespace RCompress.Wire.Script

variable {ι α : Type} {R : ι → Type} {n k w : Nat} {s : Script R α} {g : Grammar α}

theorem Safe.widen (ok : Safe n k s) (bound : n ≤ w) : Safe w k s := by
  induction s generalizing k with
  | done | bad => trivial
  | need g next ih =>
    exact ⟨ok.1,fun x bs yes => Nat.le_trans (ok.2.1 x bs yes) bound,
      fun x a accepted => ih x (ok.2.2 x a accepted)⟩

theorem Models.widen (ok : Models n k s g) (bound : n ≤ w) : Models w k s g :=
  ⟨ok.safe.widen bound,ok.exact⟩

end RCompress.Wire.Script
