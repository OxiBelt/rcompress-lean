import Init

/-!
Independent budget coefficients packed in one natural. Congruences
are valid without coefficient bounds. The no-carry bound is needed
when a digit is *observed*.
-/
namespace RCompress.PrefixCode.Threshold.Series

def radix : Nat := 2^80
def top := radix^255

def digits (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => digits f n + f n * radix^n

def shift (k : Nat) (f : Nat → Nat) (i : Nat) := if k ≤ i then f (i-k) else 0

variable {n m k : Nat} {f g : Nat → Nat}

theorem congr (eq : ∀ i, i < n → f i = g i) : digits f n = digits g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [digits,digits,eq n (by omega),ih (by intro i le; exact eq i (by omega))]

theorem plus (f g : Nat → Nat) (n : Nat) :
    digits (fun i => f i+g i) n = digits f n + digits g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [digits,digits,digits,ih,Nat.add_mul]
    omega

theorem low (f : Nat → Nat) (n : Nat) :
    digits f (n+1) % radix^n = digits f n % radix^n := by
  rw [digits,Nat.add_mul_mod_self_right]

theorem step (f : Nat → Nat) (k n : Nat) :
    digits (shift (k+1) f) (n+1) = digits (shift k f) n * radix := by
  induction n with
  | zero => simp [digits,shift]
  | succ n ih =>
    rw [digits,ih,digits,Nat.add_mul,Nat.pow_succ]
    have eq : shift (k+1) f (n+1) = shift k f n := by simp [shift]
    rw [eq,Nat.mul_assoc]

theorem shifted (f : Nat → Nat) (k n : Nat) :
    digits f n * radix^k % radix^n = digits (shift k f) n % radix^n := by
  induction k generalizing n with
  | zero => simp [show shift 0 f = f by funext i; simp [shift]]
  | succ k ih =>
    cases n with
    | zero => simp [digits]
    | succ n =>
      rw [step,Nat.pow_succ _ k,Nat.pow_succ _ n,← Nat.mul_assoc,
        Nat.mul_mod_mul_right,Nat.mul_mod_mul_right,← Nat.mod_mul_mod,low,
        Nat.mod_mul_mod,ih]

theorem bounded (bound : ∀ i, i < n → f i < radix) : digits f n < radix^n := by
  induction n with
  | zero => exact Nat.zero_lt_succ _
  | succ n ih =>
    have early := ih (by intro i hi; exact bound i (by omega))
    have late := Nat.mul_le_mul_right (radix^n) (bound n (by omega))
    rw [Nat.succ_mul] at late
    rw [digits,Nat.pow_succ']
    omega

theorem highest (bound : ∀ i, i < n → f i < radix) :
    digits f (n+1) / radix^n = f n := by
  have pos : 0 < radix^n := Nat.pow_pos (by decide)
  rw [digits,Nat.add_mul_div_right _ _ pos,Nat.div_eq_of_lt (bounded bound),Nat.zero_add]

theorem ones (n : Nat) : digits (fun _ => 1) n * (radix-1) + 1 = radix^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have eq : radix^n * (radix-1) + radix^n = radix^n * radix := by
      rw [← Nat.mul_succ,show (radix-1).succ = radix by decide]
    rw [digits,Nat.one_mul,Nat.add_mul,Nat.pow_succ]
    omega

theorem initial : (top-1)/(radix-1) = digits (fun _ => 1) 255 := by
  rw [top,← ones,Nat.add_sub_cancel,Nat.mul_div_cancel _ (by decide)]

end RCompress.PrefixCode.Threshold.Series
