import RCompress.Formats.Brotli.Prefix

namespace RCompress.Brotli

/-- Digits in wire order. The first digit represents 3 through r+2.
    Later digits increase the length with a bias of two. -/
inductive Digits (r : Nat) : List Nat → Nat → Prop where
  | first {x} : x < r → Digits r [x] (3+x)
  | more {xs n x} : Digits r xs n → x < r →
    Digits r (xs ++ [x]) (r*(n-2)+3+x)

def digits (r n : Nat) : List Nat :=
  if r < 2 ∨ n ≤ r+2 then [n-3]
  else digits r ((n-3)/r+2) ++ [(n-3)%r]
termination_by n
decreasing_by have := Nat.div_le_self (n-3) r; omega

variable {r n : Nat} {ds : List Nat}

theorem Digits.lower (ok : Digits r ds n) : 3 ≤ n := by
  cases ok <;> omega

theorem digits_spec (hr : 2 ≤ r) (n : Nat) (lo : 3 ≤ n) : Digits r (digits r n) n := by
  rw [digits]
  split
  next small =>
    have e := Digits.first (r := r) (x := n-3) (by omega)
    rwa [Nat.add_sub_of_le lo] at e
  next large =>
    have pos : 0 < r := by omega
    have nonzero : 1 ≤ (n-3)/r := (Nat.le_div_iff_mul_le pos).mpr (by simp; omega)
    have sub := digits_spec hr ((n-3)/r+2) (by omega)
    have e := Digits.more sub (Nat.mod_lt (n-3) pos)
    rw [Nat.add_sub_cancel] at e
    have eq := Nat.div_add_mod (n-3) r
    rwa [show r*((n-3)/r)+3+(n-3)%r = n by omega] at e
termination_by n
decreasing_by have := Nat.div_le_self (n-3) r; omega

theorem Digits.unique (ok : Digits r ds n) (hr : 2 ≤ r) : digits r n = ds := by
  induction ok with
  | first lt => rw [digits,ite_eq_left (Or.inr (by omega))]; simp
  | @more xs n x path lt ih =>
    have lo := path.lower
    have ge : r ≤ r*(n-2) := Nat.le_mul_of_pos_right _ (by omega)
    have pos : 0 < r := by omega
    rw [digits,ite_eq_right (by omega),
      show r*(n-2)+3+x-3 = x + r*(n-2) by omega,
      Nat.add_mul_div_left _ _ pos, Nat.div_eq_of_lt lt,Nat.zero_add,Nat.sub_add_cancel (by omega),
      Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt lt,ih]

theorem Digits.evaluate (ok : Digits r ds n) :
    ds.foldl (fun old x => r*(old-2)+3+x) 0 = n := by
  induction ok with
  | first => simp
  | more _ _ ih => rw [List.foldl_append,ih];rfl

theorem Digits.fits (ok : Digits r ds n) : ∀ x ∈ ds, x < r := by
  induction ok with
  | first v => simpa
  | more _ lt ih => rw [List.forall_mem_append]; exact ⟨ih,by simpa⟩

/-- At least 2^k+1 values are produced by k digits, regardless of
    whether the radix is four or eight. -/
theorem Digits.depth (ok : Digits r ds n) (hr : 2 ≤ r) :
    2^ds.length + 1 ≤ n := by
  induction ok with
  | first => simp
  | @more xs n x path lt ih =>
    have mul := Nat.mul_le_mul_right (n-2) hr
    rw [List.length_append,List.length_singleton,Nat.pow_succ]
    omega

/-- One zero-bit code-length symbol (16) with implicit initial width 8
    suffices to transmit the full byte alphabet at equal lengths. -/
def uniformHeader : Wire.Bits :=
  Wire.low 2 3 ++ ((clOrder.drop 3).flatMap fun s => putSmall (if s = 16 then 1 else 0)) ++
    Wire.putFields 2 (digits 4 256)

theorem uniform_size : uniformHeader.length = 42 := by decide +kernel

end RCompress.Brotli
