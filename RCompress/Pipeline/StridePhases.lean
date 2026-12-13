import RCompress.Pipeline.Exchange

namespace RCompress.LZ.Exchange

variable {d w : Nat}

/-- The aligned cycle has no earlier return, even for overlapping words. -/
theorem aligned (hd : 0 < d) (w k : Nat) : d ∣ w*k ↔ quota d w ∣ k := by
  let g := Nat.gcd d w
  have h : 0 < g := Nat.gcd_pos_of_pos_left w hd
  have a : g * (d / g) = d := Nat.mul_div_cancel' (Nat.gcd_dvd_left d w)
  have b : g * (w / g) = w := Nat.mul_div_cancel' (Nat.gcd_dvd_right d w)
  exact ⟨fun dvd => (Nat.coprime_div_gcd_div_gcd h).dvd_of_dvd_mul_left
    (Nat.dvd_of_mul_dvd_mul_left h (by rw [a,← Nat.mul_assoc,b];exact dvd)),
    fun dvd => by
      have ok := Nat.mul_dvd_mul_left g (Nat.dvd_trans dvd (Nat.dvd_mul_left k (w / g)))
      unfold quota at ok
      change g * (d/g) ∣ g * (w/g*k) at ok
      rwa [a,← Nat.mul_assoc,b] at ok⟩

theorem equalAfter (hd : 0 < d) (w i k : Nat) :
    w*i % d = w*(i+k) % d ↔ quota d w ∣ k := by
  rw [← aligned hd,Nat.mul_add]
  constructor
  · intro eq
    have a := Nat.mod_add_div (w*i) d
    have b := Nat.mod_add_div (w*i+w*k) d
    rw [← eq] at b
    rw [show w*k = d*((w*i+w*k)/d)-d*(w*i/d) by omega]
    exact Nat.dvd_sub (Nat.dvd_mul_right ..) (Nat.dvd_mul_right ..)
  · intro dvd
    rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd dvd,Nat.add_zero,Nat.mod_mod]

theorem phase (hd : 0 < d) (w i : Nat) :
    w * (i % quota d w) % d = w*i % d := by
  have same := (equalAfter hd w (i % quota d w) (quota d w * (i / quota d w))).mpr
    (Nat.dvd_mul_right ..)
  rwa [Nat.mod_add_div] at same

theorem phase_iff (hd : 0 < d) (w i j : Nat) :
    w*i % d = w*j % d ↔ i % quota d w = j % quota d w := by
  suffices ∀ a b, a ≤ b → (w*a % d = w*b % d ↔ a % quota d w = b % quota d w) by
    rcases Nat.le_total i j with le|le
    · exact this i j le
    · rw [eq_comm,eq_comm (a := i % _)]
      exact this j i le
  intro a b le
  constructor
  · intro eq
    have e := (equalAfter hd w a (b-a)).mp (by rwa [Nat.add_sub_of_le le])
    have same : a % quota d w = (a+(b-a)) % quota d w := by
      rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd e,Nat.add_zero,Nat.mod_mod]
    rwa [Nat.add_sub_of_le le] at same
  · intro eq
    rw [← phase hd w a,← phase hd w b,eq]

end RCompress.LZ.Exchange
