import RCompress.Formats.Brotli.Reference.NumericInverse

namespace RCompress.Brotli.Singleton
open Wire Encode

def ordinaryMax := 536871000

def regular (k : Nat) :=
  if k < 6 then 0
  else if k < 8 then 16
  else if k = 8 then 48
  else if k < 34 then 2^(k-4)+80
  else ordinaryMax

set_option maxHeartbeats 4000000 in
theorem countEnvelope : ∀ p : Fin 4, ∀ q : Fin 16, ∀ w : Fin 25,
    max 16 (reach (params false (p,q)) w.val) ≤ regular (field false (p,q)+w.val) := by
  decide +kernel

theorem cutoff : ∀ p : Fin 4, ∀ q : Fin 16,
    reach (params false (p,q)) 24 ≤ ordinaryMax := by decide +kernel

theorem regularCap (k : Nat) : regular k ≤ ordinaryMax := by
  unfold regular ordinaryMax
  repeat' split
  all_goals first | omega | (have hi := Nat.pow_le_pow_right (by decide : 0 < 2) (show k-4 ≤ 29 by omega);omega)

theorem regularLow {c : ConfigId} {i : Index} {d : Nat} (ok : legal false c i d) :
    6 ≤ fee false c i ∧ d ≤ regular (fee false c i) ∧ d ≤ ordinaryMax := by
  have hi : (params false c).bits i.code ≤ 24 := (params false c).bit_limit ok.1
  have w := countEnvelope c.1 c.2 ⟨_,Nat.lt_succ_of_le hi⟩
  have lim : d ≤ regular (fee false c i) := Nat.le_trans (furthest ok) w
  exact ⟨Nat.le_trans (envelope c.1 c.2).1 (Nat.le_add_right ..),lim,
    Nat.le_trans lim (regularCap _)⟩

end RCompress.Brotli.Singleton
