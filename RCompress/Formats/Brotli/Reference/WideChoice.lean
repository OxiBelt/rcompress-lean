import RCompress.Formats.Brotli.Reference.OrdinaryMinimum

namespace RCompress.Brotli.Singleton
open Wire Encode

def wideMax := 2^63-16

def widePrice (d : Nat) := fee true wide (numeric (params true wide) d)

theorem widest (k : Nat) : reach (params true wide) k = 2^(k+4)-16 := by
  have low := Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ k+2 by omega)
  change 0+(2^(k+2)-4)*4 = _
  rw [show k+4 = k+2+2 by omega,Nat.pow_add 2 (k+2) 2]
  omega

theorem largeCode {d : Nat} (low : 0 < d) (cap : d ≤ wideMax) :
    legal true wide (numeric (params true wide) d) d ∧ widePrice d ≤ 68 := by
  exact eligible (large := true) (c := wide) (k := 59) low cap (by decide +kernel)

theorem largeFits {d k : Nat} (low : 240 < d) (cap : d ≤ wideMax) (fit : d ≤ extended k) :
    widePrice d ≤ k := by
  by_cases hi : 68 ≤ k
  · exact Nat.le_trans (largeCode (by omega) cap).2 hi
  have slope : d ≤ 2^(k-5)-16 := by unfold extended at fit;omega
  have min : 9 ≤ k := by
    by_cases lt : k < 9
    · have small := Nat.pow_le_pow_right (by decide : 0 < 2) (show k-5 ≤ 3 by omega)
      omega
    omega
  have bound : d ≤ reach (params true wide) (k-9) := by
    rw [widest,show k-9+4 = k-5 by omega]
    exact slope
  have allowed : (params true wide).afterDirect+2*(k-9)*(params true wide).scale ≤
      (params true wide).cutoff 63 := by
    change 16+2*(k-9)*4 ≤ 488
    omega
  have yes := (eligible (by omega) bound allowed).2
  rw [show field true wide = 9 by rfl,show 9+(k-9) = k by omega] at yes
  exact yes

theorem wideOptimal {d : Nat} {c : ConfigId} {i : Index}
    (low : 240 < d) (cap : d ≤ wideMax) (alt : legal true c i d) :
    widePrice d ≤ fee true c i := largeFits low cap (wideLow alt).2

end RCompress.Brotli.Singleton
