import RCompress.Cost.PinTrace

namespace RCompress.PhaseCache

variable {p k n : Nat} {c : Trace}

def benefit (p k n : Nat) :=
  (n-p)/p * min k p + min k ((n-p)%p)

def need (p n : Nat) := min p (n-p)

def reserve (p k n : Nat) := min k (need p n)

theorem Legal.rounds (ok : Legal p k c) (q : Nat) :
    hits c p 0 (p*(q+1)) ≤ q * min k p := by
  induction q with
  | zero =>
    simp only [Nat.zero_add,Nat.mul_one,Nat.zero_mul,ok.cold (Nat.le_refl p)]
    exact Nat.le_refl _
  | succ q ih =>
    rw [Nat.mul_succ,append,Nat.zero_add,Nat.succ_mul]
    exact Nat.add_le_add ih (ok.limit (Nat.le_refl p) _)

theorem pinRounds (cap : k ≤ p) (q : Nat) :
    hits (pin k) p 0 (p*(q+1)) = q * min k p := by
  induction q with
  | zero =>
    simp only [Nat.zero_add,Nat.mul_one,Nat.zero_mul,(legalPin cap).cold (Nat.le_refl p)]
  | succ q ih =>
    rw [Nat.mul_succ,append,Nat.zero_add,Nat.succ_mul,ih,tight cap (Nat.le_refl p)]

theorem divide (ge : p ≤ n) :
    p*((n-p)/p+1)+(n-p)%p = n := by
  rw [Nat.mul_succ]
  have := Nat.mod_add_div (n-p) p
  omega

theorem Legal.upper (ok : Legal p k c) (pos : 0 < p) (n : Nat) :
    hits c p 0 n ≤ benefit p k n := by
  by_cases ge : p ≤ n
  · have left := ok.rounds ((n-p)/p)
    have right := ok.limit (Nat.le_of_lt (Nat.mod_lt (n-p) pos)) ((n-p)/p+1)
    have eq := append c p 0 (p*((n-p)/p+1)) ((n-p)%p)
    rw [Nat.zero_add,divide ge] at eq
    rw [eq];exact Nat.add_le_add left right
  · rw [ok.cold (by omega)];exact Nat.zero_le _

theorem pinExact (cap : k ≤ p) (pos : 0 < p) (n : Nat) :
    hits (pin k) p 0 n = benefit p k n := by
  by_cases ge : p ≤ n
  · have eq := append (pin k) p 0 (p*((n-p)/p+1)) ((n-p)%p)
    rw [Nat.zero_add,divide ge,pinRounds cap,
      tight cap (Nat.le_of_lt (Nat.mod_lt _ pos))] at eq
    exact eq
  · rw [(legalPin cap).cold (by omega)];simp [benefit,Nat.sub_eq_zero_of_le (by omega : n ≤ p)]

theorem economical (pos : 0 < p) (k n : Nat) :
    benefit p (reserve p k n) n = benefit p k n := by
  by_cases small : n-p < p
  · rw [benefit,benefit,Nat.div_eq_of_lt small,Nat.mod_eq_of_lt small,Nat.zero_mul,Nat.zero_mul]
    unfold reserve need;omega
  · have a : min (reserve p k n) p = min k p := by unfold reserve need;omega
    have b : min (reserve p k n) ((n-p)%p) = min k ((n-p)%p) := by
      have := Nat.mod_lt (n-p) pos
      unfold reserve need;omega
    rw [benefit,benefit,a,b]

theorem best (pos : 0 < p) (k n : Nat) :
    Legal p k (pin (reserve p k n)) ∧
    hits (pin (reserve p k n)) p 0 n = benefit p k n ∧
    ∀ c, Legal p k c → hits c p 0 n ≤ hits (pin (reserve p k n)) p 0 n := by
  have h : reserve p k n ≤ p := by unfold reserve need;omega
  have eq := (pinExact h pos n).trans (economical pos k n)
  have ok := legalPin h
  exact ⟨⟨ok.empty,fun i => Nat.le_trans (ok.bound i) (Nat.min_le_left ..),ok.step⟩,
    eq,fun _ leg => eq.symm ▸ leg.upper pos n⟩

end RCompress.PhaseCache
