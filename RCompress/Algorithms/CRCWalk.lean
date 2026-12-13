import RCompress.Algorithms.CRCLadder

namespace RCompress.CRC.Pivot

/-- The coefficients in one residue class form a prefix XOR chain. -/
def chain (d r q : Nat) := ticks (8*r) (series d top (q+1))

theorem fromFactor {d r : Nat} (live : r < d) (q : Nat) :
    factor d (r+d*q) = chain d r q := by
  rw [factor_eq,Nat.add_mul_div_left _ _ (by omega : 0 < d),Nat.div_eq_of_lt live,
    Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt live,Nat.zero_add]
  rfl

theorem start (d r : Nat) : chain d r 0 = multiplier r := by
  simp only [chain,multiplier_eq,series,Nat.mul_zero,ticks.eq_1,BitVec.zero_xor]

theorem extend (d r q : Nat) :
    chain d r (q+1) = chain d r q ^^^ multiplier (r+d*(q+1)) := by
  rw [chain,series,ticks_xor,← ticks_add,chain,multiplier_eq,Nat.mul_add 8 r]

def walk (read : Nat → Word) (d r lo dist : Nat) (seed : Word) :=
  dist.fold (fun j _ x => x ^^^ read (r+d*(lo+j+1))) seed

theorem step (read : Nat → Word) (d r lo dist : Nat) (seed : Word) :
    walk read d r lo (dist+1) seed =
      walk read d r lo dist seed ^^^ read (r+d*(lo+dist+1)) := Nat.fold_succ ..

variable {d r limit : Nat} {read : Nat → Word}

theorem path (cache : ∀ i ≤ limit, read i = multiplier i)
    (lo m : Nat) (ok : r+d*(lo+m) ≤ limit) (seed : Word) :
    walk read d r lo m seed = seed ^^^ chain d r lo ^^^ chain d r (lo+m) := by
  induction m with
  | zero => simp [walk,BitVec.xor_assoc]
  | succ m ih =>
    have fit : r+d*(lo+m+1) ≤ limit := by rwa [Nat.add_assoc]
    have small : r+d*(lo+m) ≤ limit := by rw [Nat.mul_succ] at fit;omega
    rw [step,ih small,cache _ fit,← Nat.add_assoc lo m 1,extend,BitVec.xor_assoc _ (chain d r (lo+m))]

def gap (a b : Nat) := max a b - min a b

def patch (read : Nat → Word) (d r q a : Nat) (seed : Word) :=
  walk read d r (min a q) (gap a q) seed

theorem patched (cache : ∀ i ≤ limit, read i = multiplier i) (a q : Nat)
    (src : r+d*a ≤ limit) (dst : r+d*q ≤ limit) :
    patch read d r q a (chain d r a) = chain d r q := by
  have eq : min a q + gap a q = max a q := by unfold gap;omega
  have fit : r+d*(min a q + gap a q) ≤ limit := by
    rw [eq];rcases Nat.le_total a q with le|le
    · rwa [Nat.max_eq_right le]
    · rwa [Nat.max_eq_left le]
  rw [patch,path cache _ _ fit,eq]
  rcases Nat.le_total a q with le|le
  · rw [Nat.min_eq_left le,Nat.max_eq_right le,BitVec.xor_self,BitVec.zero_xor]
  · rw [Nat.min_eq_right le,Nat.max_eq_left le,BitVec.xor_comm _ (chain d r q),
      BitVec.xor_assoc,BitVec.xor_self,BitVec.xor_zero]

end RCompress.CRC.Pivot
