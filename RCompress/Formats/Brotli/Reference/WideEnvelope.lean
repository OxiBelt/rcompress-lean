import RCompress.Formats.Brotli.Reference.OrdinaryEnvelope

namespace RCompress.Brotli.Singleton
open Wire Encode

/-- Upper bound for wide codes. Sharpness is only needed for
    distances above the largest ordinary distance. -/
def extended (k : Nat) := max 240 (2^(k-5)-16)

set_option maxHeartbeats 6000000 in
theorem wideEnvelope : ∀ p : Fin 4, ∀ q : Fin 16, ∀ w : Fin 63,
    max 16 (reach (params true (p,q)) w.val) ≤ extended (field true (p,q)+w.val) := by
  decide +kernel

theorem wideLow {c : ConfigId} {i : Index} {d : Nat} (ok : legal true c i d) :
    8 ≤ fee true c i ∧ d ≤ extended (fee true c i) := by
  have hi : (params true c).bits i.code ≤ 62 := (params true c).bit_limit ok.1
  have w := wideEnvelope c.1 c.2 ⟨_,Nat.lt_succ_of_le hi⟩
  exact ⟨Nat.le_trans (envelope c.1 c.2).2.2.1 (Nat.le_add_right ..),
    Nat.le_trans (furthest ok) w⟩

theorem fitsRegular {k d : Nat} (room : d ≤ ordinaryMax) (low : 8 ≤ k)
    (wide : d ≤ extended k) : d ≤ regular (k+13) := by
  unfold extended at wide
  rw [regular,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega)]
  split
  · have step := Nat.pow_le_pow_right (by decide : 0 < 2) (show k-5 ≤ k+13-4 by omega)
    have enough := Nat.pow_le_pow_right (by decide : 0 < 2) (show 8 ≤ k+13-4 by omega)
    omega
  · exact room

end RCompress.Brotli.Singleton
