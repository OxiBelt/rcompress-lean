import RCompress.Formats.Container.TileMixed

namespace RCompress.Container.Tiles.Aggregate.Predict

def baseAt (k : Nat) := if k = 2 then 4 else (409*k+59) >>> 8
def skip (k : Nat) := Nat.testBit 1188950301625819396 k

def lower (k : Nat) (bit : Bool) :=
  if bit && !skip k then baseAt k+1 else baseAt k

def edge (k : Nat) := 3*2^(k-1)

/-- Containment on each half-open leading-bit interval. -/
def certified (k : Nat) :=
  let a := lower k false
  let b := lower k true
  decide (offset a ≤ 2^k ∧ edge k ≤ offset (a+2) ∧
    offset b ≤ edge k ∧ 2^(k+1) ≤ offset (b+2) ∧ a ≤ 102 ∧ b ≤ 103)

set_option maxRecDepth 8192 in
theorem grid : (List.range' 2 63).all certified = true := by decide +kernel

theorem second {i k : Nat} (lo : 2^k ≤ i) (hi : i < 2^(k+1)) (ok : 2 ≤ k) :
    i.testBit (k-1) = decide (edge k ≤ i) := by
  have t : 2^k = 2*2^(k-1) := by
    conv => lhs;rw [show k = (k-1)+1 by omega,Nat.pow_succ,Nat.mul_comm]
  have positive := Nat.two_pow_pos (k-1)
  rw [t] at lo
  rw [Nat.pow_succ,t] at hi
  rw [Nat.testBit_eq_decide_div_mod_eq,edge]
  have min : 2 ≤ i / 2^(k-1) := (Nat.le_div_iff_mul_le positive).mpr lo
  have max : i / 2^(k-1) < 4 := (Nat.div_lt_iff_lt_mul positive).mpr (by omega)
  have cut : 3 ≤ i / 2^(k-1) ↔ 3*2^(k-1) ≤ i := Nat.le_div_iff_mul_le positive
  by_cases h : 3*2^(k-1) ≤ i
  · rw [show i/2^(k-1) = 3 by omega,decide_eq_true h]
    rfl
  · rw [show i/2^(k-1) = 2 by omega,decide_eq_false h]
    rfl

def start (i : Nat) :=
  let k := i.log2
  lower k (i.testBit (k-1))

theorem close {i : Nat} (good : 4 ≤ i) (small : i < 2^65) :
    offset (start i) ≤ i ∧ i < offset (start i+2) ∧ start i ≤ 103 := by
  let k := i.log2
  have zero : i ≠ 0 := by omega
  have first : 2 ≤ k := Nat.le_of_not_gt (by
    intro lt
    have h := (Nat.log2_lt zero).mp lt
    omega)
  have last : k < 65 := (Nat.log2_lt zero).mpr small
  have lo := Nat.log2_self_le zero
  have hi : i < 2^(k+1) := Nat.lt_log2_self
  have h := List.all_eq_true.mp grid k (List.mem_range'.mpr ⟨k-2,by omega,by omega⟩)
  simp only [certified,decide_eq_true_eq] at h
  change offset (lower k _) ≤ i ∧ i < offset (lower k _ + 2) ∧ lower k _ ≤ 103
  rw [second lo hi first]
  by_cases right : edge k ≤ i
  · rw [decide_eq_true right];exact ⟨Nat.le_trans h.2.2.1 right,
      Nat.lt_of_lt_of_le hi h.2.2.2.1,h.2.2.2.2.2⟩
  · rw [decide_eq_false right]
    exact ⟨Nat.le_trans h.1 lo,Nat.lt_of_lt_of_le (Nat.lt_of_not_ge right) h.2.1,
      Nat.le_succ_of_le h.2.2.2.2.1⟩

end RCompress.Container.Tiles.Aggregate.Predict

namespace RCompress.Container.Tiles.Aggregate.Predict

def locate (i : Nat) :=
  if i < 4 then i
  else
    let j := start i
    if i < offset (j+1) then j else j+1

theorem contains {i : Nat} (small : i < 2^65) :
    offset (locate i) ≤ i ∧ i < offset (locate i+1) := by
  rw [locate]
  split
  next tiny =>
    have eq : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases eq with rfl|rfl|rfl|rfl <;> decide +kernel
  next active =>
    have h := close (Nat.le_of_not_gt active) small
    simp only
    split
    next lt => exact ⟨h.1,lt⟩
    next ge => exact ⟨Nat.le_of_not_gt ge,h.2.1⟩

theorem unique {i n : Nat} (small : i < 2^65) (lo : offset n ≤ i) (hi : i < offset (n+1)) :
    locate i = n := by
  obtain ⟨left,right⟩ := contains small
  rcases Nat.lt_trichotomy (locate i) n with eq|eq|eq
  · exact False.elim (Nat.not_lt_of_ge (Nat.le_trans (mono (Nat.succ_le_of_lt eq)) lo) right)
  · exact eq
  · exact False.elim (Nat.not_lt_of_ge (Nat.le_trans (mono (Nat.succ_le_of_lt eq)) left) hi)

theorem valid {i : Nat} (small : i < 2^65) :
    locate i ≤ 103 ↔ i < 36451839895095363876 := by
  have lim : offset 104 = 36451839895095363876 := by decide +kernel
  obtain ⟨left,right⟩ := contains small
  constructor
  · intro le
    have := mono (n := locate i+1) (m := 104) (by omega)
    omega
  · intro lt
    by_cases le : locate i ≤ 103
    · exact le
    have := mono (n := 104) (m := locate i) (by omega)
    omega

theorem local_range {i : Nat} (small : i < 2^65) :
    i-offset (locate i) < count (locate i) := by
  obtain ⟨lo,hi⟩ := contains small
  rw [offset] at hi
  omega

theorem one_bit_trap :
    (16 : Nat).log2 = (19 : Nat).log2 ∧ (19 : Nat).log2 = (28 : Nat).log2 ∧
    locate 16 = 6 ∧ locate 19 = 7 ∧ locate 28 = 8 := by decide +kernel

end RCompress.Container.Tiles.Aggregate.Predict
