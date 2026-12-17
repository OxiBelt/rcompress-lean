import RCompress.Formats.Brotli.Segmentation.SkipCounter

namespace RCompress.Brotli.Segment

/-- Little-endian radix digits encode the outgoing counter at
    each possible incoming counter. -/
def encode (d : Nat) (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k+1 => f 0+d*encode d (fun i => f (i+1)) k

def digit (d c i : Nat) := c/d^i%d

def Bounded (d : Nat) (f : Nat → Nat) (k : Nat) := ∀ i < k, f i < d

variable {d n i c : Nat} {f g : Nat → Nat}

theorem tail (h : Bounded d f (n+1)) : Bounded d (fun i => f (i+1)) n :=
  fun _ hi => h _ (Nat.succ_lt_succ hi)

theorem limit (h : Bounded d f n) : encode d f n < d^n := by
  induction n generalizing f with
  | zero => simp [encode]
  | succ n ih =>
    have z := h 0 (Nat.zero_lt_succ _)
    have few := Nat.mul_le_mul_left d (Nat.succ_le_of_lt (ih (tail h)))
    rw [Nat.mul_succ] at few
    rw [encode,Nat.pow_succ']
    omega

theorem next (d c i : Nat) : digit d c (i+1) = digit d (c/d) i := by
  rw [digit,digit,Nat.pow_succ',Nat.div_div_eq_div_mul]

theorem read (h : Bounded d f n) (lo : i < n) : digit d (encode d f n) i = f i := by
  induction n generalizing i f with
  | zero => omega
  | succ n ih =>
    have z := h 0 (Nat.zero_lt_succ _)
    have pos : 0 < d := by omega
    rw [encode]
    cases i with
    | zero => simp [digit,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt z]
    | succ i =>
      rw [next,Nat.add_mul_div_left _ _ pos,Nat.div_eq_of_lt z,Nat.zero_add]
      exact ih (tail h) (by omega)

theorem same (eq : ∀ i < n, f i = g i) : encode d f n = encode d g n := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    rw [encode,encode,eq 0 (by omega),ih (g := fun i => g (i+1))
      (fun i l => eq _ (by omega))]

theorem repack (pos : 0 < d) (le : c < d^n) : encode d (digit d c) n = c := by
  induction n generalizing c with
  | zero => simp at le;rw [encode,le]
  | succ n ih =>
    have small : c/d < d^n := (Nat.div_lt_iff_lt_mul pos).mpr (by
      rw [Nat.pow_succ] at le;exact le)
    rw [encode,show (fun i => digit d c (i+1)) = digit d (c/d) from funext (next d c),
      ih small]
    simp [digit,Nat.mod_add_div]

end RCompress.Brotli.Segment
