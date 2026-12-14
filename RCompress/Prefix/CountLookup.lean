import RCompress.Prefix.CountSeries

namespace RCompress.PrefixCode.Threshold.Series
open Enumerate

def digit (z i : Nat) := z / radix^i % radix

theorem shorten (f : Nat → Nat) {n m : Nat} (le : m ≤ n) :
    digits f n % radix^m = digits f m % radix^m := by
  induction n with
  | zero => rw [show m = 0 by omega]
  | succ n ih =>
    by_cases eq : m = n+1
    · rw [eq]
    · have small : m ≤ n := by omega
      rw [← Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow radix small),low,
        Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow radix small),ih small]

theorem read {f : Nat → Nat} {b : Nat} (le : b ≤ 254) (cap : ∀ i, i < 255 → f i < radix) :
    digit (digits f 255) b = f b := by
  have small : digits f (b+1) < radix^(b+1) := bounded (fun i lt => cap i (by omega))
  rw [digit,← Nat.mod_mul_right_div_self,← Nat.pow_succ,shorten _ (by omega),
    Nat.mod_eq_of_lt small,highest (fun i lt => cap i (by omega))]

theorem coefficient {r b : Nat} (cap : r ≤ 10) (le : b ≤ 254) (p : Nat) :
    digit (layer r p) b = count r p b := by
  rw [correct cap,read le (fun i lt => small cap p lt)]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem direct_count : count 10 1 127 = 3105072736 := by
  rw [← coefficient (by decide : 10 ≤ 10) (by decide : 127 ≤ 254)]
  decide +kernel

end RCompress.PrefixCode.Threshold.Series
