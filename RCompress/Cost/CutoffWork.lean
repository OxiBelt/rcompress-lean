import RCompress.Experiments.CutoffPeak

namespace RCompress.Brotli.Peak
open Wire

def params (p direct : Nat) : Distances := ⟨p,direct*2^p,true⟩

variable {post direct : Nat}

theorem physical (lo : post < 4) (hi : direct < 16) : (params post direct).Physical := by
  have cap := Nat.pow_le_pow_right (by decide : 0 < 2) (show post ≤ 3 by omega)
  exact ⟨show post ≤ 3 by omega,Nat.mul_le_mul (by omega : direct ≤ 15) cap⟩

theorem ceiling (p : Distances) (ok : p.Physical) :
    p.alphabet ≤ 1128 ∧ p.cutoff 63 ≤ 1056 ∧ p.cutoff 31 ≤ 544 := by
  have bytes : p.direct ≤ 120 := ok.2
  have bits : p.postBits ≤ 3 := ok.1
  rcases (show p.postBits = 0 ∨ p.postBits = 1 ∨ p.postBits = 2 ∨ p.postBits = 3 by omega) with h|h|h|h <;>
    cases big : p.large <;> simp [Distances.alphabet,Distances.afterDirect,Distances.cap,Distances.scale,
      Distances.cutoff,Distances.endOf,Distances.edge,h,big] <;> omega

theorem thresholds (i : Nat) (hi : i < 16) :
    (1024 ≤ (parameters i).cutoff 63 ↔ 11 ≤ i) ∧
    (512 ≤ (parameters i).cutoff 31 ↔ 11 ≤ i) := by
  have all : ∀ j : Fin 16,
      (1024 ≤ (parameters j.val).cutoff 63 ↔ 11 ≤ j.val) ∧
      (512 ≤ (parameters j.val).cutoff 31 ↔ 11 ≤ j.val) := by decide +kernel
  exact all ⟨i,hi⟩

theorem saturated :
    highest.alphabet = 1128 ∧ highest.cutoff 63 = 1056 ∧ highest.cutoff 31 = 544 ∧
    256*highest.alphabet = 288768 := by decide +kernel

/-- One extra zero belongs to the eleven-bit identifier. Decoding the
    simple form as a smaller alphabet leaves that bit for the next field. -/
theorem shifted (tail : Bits) :
    (Bounded.limited highest.alphabet (highest.cutoff 31)).run
      (Uniform.leaf highest.alphabet 0 ++ tail) = some (.single 0,tail) ∧
    (prefixCode (highest.cutoff 31)).run (Uniform.leaf highest.alphabet 0 ++ tail) =
      some (.single 0,false::tail) := by
  obtain ⟨a,_,b,_⟩ := saturated
  rw [a,b]
  constructor
  · refine (Bounded.limited_iff (by decide : 544 ≤ 1128)).mpr ⟨Uniform.leaf_read (by decide) _,?_⟩
    intro s live
    change 0 = s at live;omega
  · have eq : Uniform.leaf 1128 0 = Uniform.leaf 544 0 ++ [false] := by decide +kernel
    rw [eq,List.append_assoc]
    exact Uniform.leaf_read (by decide) _

end RCompress.Brotli.Peak
