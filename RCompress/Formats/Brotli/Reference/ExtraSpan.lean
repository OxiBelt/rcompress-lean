import RCompress.Formats.Brotli.Reference.DistanceMode

namespace RCompress.Brotli.Singleton
open Wire Encode

def reach (p : Distances) (w : Nat) := p.direct+(2^(w+2)-4)*p.scale

theorem monotone (p : Distances) {v w : Nat} (le : v ≤ w) : reach p v ≤ reach p w := by
  have h := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.add_le_add_right le 2)
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.sub_le_sub_right h 4)) _

theorem cacheRange : ∀ i : Fin 16, ({} : Recent).short i.val ≤ 16 := by decide +kernel

theorem explicitBound {p : Distances} {r : Recent} {d : Nat} {i : Index}
    (h : i.Valid p r d) (numeric : 16 ≤ i.code) :
    d ≤ reach p (p.bits i.code) := by
  obtain ⟨_,bits,eq,_⟩ := h
  rw [Distances.resolve,ite_eq_right (Nat.not_lt.mpr numeric)] at eq
  unfold reach
  split at eq
  next direct =>
    unfold Distances.afterDirect at direct
    omega
  next far =>
    have high : 1 ≤ p.bits i.code := by rw [Distances.bits,ite_eq_right far];omega
    have pow : 2 ≤ 2^p.bits i.code :=
      Nat.pow_le_pow_right (by decide : 0 < 2) high
    have pos : 0 < p.scale := Nat.two_pow_pos _
    have top := Nat.mod_lt (i.code-p.afterDirect) pos
    have upper := Nat.mul_le_mul_right (2^p.bits i.code)
      (show 2+p.row i.code%2 ≤ 3 by omega)
    have reach : (2+p.row i.code%2)*2^p.bits i.code-4+i.extra+1 ≤
        2^(p.bits i.code+2)-4 := by
      rw [Nat.pow_add]
      omega
    have scale := Nat.mul_le_mul_right p.scale reach
    rw [Nat.succ_mul] at scale
    unfold Distances.fromExtra at eq
    dsimp only at eq
    omega

theorem furthest {p : Distances} {d : Nat} {i : Index} (ok : i.Valid p {} d) :
    d ≤ max 16 (reach p (p.bits i.code)) := by
  by_cases cache : i.code < 16
  · have eq := (Index.short ok cache).2.2
    exact Nat.le_trans (show d ≤ 16 by rw [← eq];exact cacheRange ⟨i.code,cache⟩) (Nat.le_max_left ..)
  · exact Nat.le_trans (explicitBound ok (by omega)) (Nat.le_max_right ..)

end RCompress.Brotli.Singleton
