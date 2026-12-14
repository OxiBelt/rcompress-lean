import RCompress.Formats.Zstd.Header

/-!
Invert the non-single-segment descriptor, extending its formula
to all natural indices for the proof. Only 0 through 255 fit the
wire. Single-segment windows follow the content size separately.
-/
namespace RCompress.Zstd.Grid

def tick (e : Nat) := 2^(7+e)

theorem positive (e : Nat) : 0 < tick e := Nat.two_pow_pos _

theorem form (i : Nat) :
    windowSize i = (8+i%8)*tick (i/8) := by
  have base : 2^(10+i/8) = 8 * tick (i/8) := by
    rw [show 10+i/8 = 3+(7+i/8) by omega,Nat.pow_add]
    rfl
  simp only [windowSize,base,Nat.mul_div_cancel_left _ (by decide : 0 < 8)]
  rw [Nat.add_mul,Nat.mul_comm _ (i%8)]

theorem succ (i : Nat) : windowSize (i+1) = windowSize i + tick (i/8) := by
  rw [form,form]
  by_cases edge : i%8 = 7
  · rw [show (i+1)%8 = 0 by omega,show (i+1)/8 = i/8+1 by omega,edge]
    unfold tick
    rw [← Nat.add_assoc,Nat.pow_succ]
    omega
  · rw [show (i+1)%8 = i%8+1 by omega,show (i+1)/8 = i/8 by omega,
      ← Nat.add_assoc,Nat.succ_mul]

theorem strict {a b : Nat} (lt : a < b) : windowSize a < windowSize b := by
  induction b with
  | zero => contradiction
  | succ b ih =>
    rw [succ]
    have := positive (b/8)
    by_cases eq : a = b
    · rw [eq]; omega
    have := ih (by omega)
    omega

theorem monotone {a b : Nat} (le : a ≤ b) : windowSize a ≤ windowSize b := by
  rcases Nat.eq_or_lt_of_le le with eq|lt
  · rw [eq]; exact Nat.le_refl _
  · exact Nat.le_of_lt (strict lt)

theorem order {a b : Nat} : windowSize a ≤ windowSize b ↔ a ≤ b := by
  refine ⟨fun le => ?_,monotone⟩
  by_cases eq : a ≤ b
  · exact eq
  have := strict (by omega : b < a)
  omega

theorem zero : windowSize 0 = 1024 := by decide
theorem maximum : windowSize 255 = 4123168604160 := by decide
theorem http : windowSize 104 = httpMax := by decide

def previous (x : Nat) :=
  let e := x.log2-10
  8*e + (x/tick e - 8)

def ceiling (n : Nat) := if n ≤ 1024 then 0 else previous (n-1)+1

variable {x i n : Nat}

theorem scale (lo : 1024 ≤ x) :
    8 ≤ x/tick (x.log2-10) ∧ x/tick (x.log2-10) < 16 := by
  have pos : x ≠ 0 := by omega
  have le := (Nat.le_log2 pos (k := 10)).mpr lo
  have eq : 8 * tick (x.log2-10) = 2^x.log2 := by
    change 2^3 * 2^(7+(x.log2-10)) = _
    rw [← Nat.pow_add,show 3+(7+(x.log2-10)) = x.log2 by omega]
  have lo' := Nat.log2_self_le pos
  have hi := Nat.lt_log2_self (n := x)
  rw [Nat.pow_succ] at hi
  rw [Nat.le_div_iff_mul_le (positive _),Nat.div_lt_iff_lt_mul (positive _)]
  omega

theorem bracket (lo : 1024 ≤ x) :
    windowSize (previous x) ≤ x ∧ x < windowSize (previous x+1) := by
  let e := x.log2-10
  obtain ⟨a,b⟩ := scale lo
  have gap : x/tick e - 8 < 8 := by unfold e; omega
  have div : previous x / 8 = e := by
    unfold previous
    rw [Nat.mul_add_div (by decide : 0 < 8),Nat.div_eq_of_lt gap,Nat.add_zero]
  have rem : 8 + previous x % 8 = x/tick e := by
    unfold previous
    rw [Nat.mul_add_mod,Nat.mod_eq_of_lt gap,Nat.add_sub_of_le a]
  rw [succ,form,rem,div]
  exact ⟨Nat.div_mul_le_self ..,Nat.lt_div_mul_add (positive _)⟩

end RCompress.Zstd.Grid
