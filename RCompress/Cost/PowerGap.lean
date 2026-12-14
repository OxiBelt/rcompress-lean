import Init

namespace RCompress.Brotli.Common

/-- A positive cut that has to translate exactly between two
    window sizes must be a difference of two powers of two. -/
def Gap (i c : Nat) := ∃ j, 2^i+c = 2^j

def upper (c : Nat) := c.log2+1
def origin (c : Nat) := (2^upper c-c).log2
def regular (i c : Nat) : Bool := decide (2^i+c = 2^upper c)

variable {i j k c : Nat}

theorem jump (pos : 0 < c) (eq : 2^i+c = 2^j) : i < j := by
  by_cases le : j ≤ i
  · have := Nat.pow_le_pow_right (by decide : 0 < 2) le;omega
  · omega

theorem recover (pos : 0 < c) (eq : 2^i+c = 2^j) :
    upper c = j ∧ origin c = i := by
  have rise := jump pos eq
  have positive := Nat.two_pow_pos i
  have before : c.log2 < j := (Nat.log2_lt (by omega)).mpr (by omega)
  have less := Nat.pow_le_pow_right (by decide : 0 < 2) (show i+1 ≤ j from rise)
  rw [Nat.pow_succ] at less
  have lo : j-1 ≤ c.log2 := by
    have last := Nat.pow_succ 2 (j-1)
    rw [show (j-1).succ = j by omega] at last
    exact (Nat.le_log2 (by omega)).mpr (by omega)
  have top : upper c = j := by unfold upper;omega
  exact ⟨top,by rw [origin,top,← eq,Nat.add_sub_cancel,Nat.log2_two_pow]⟩

theorem decide_gap (pos : 0 < c) : regular i c = true ↔ Gap i c := by
  rw [regular,decide_eq_true_eq]
  constructor
  · exact fun h => ⟨_,h⟩
  · rintro ⟨_,eq⟩
    rwa [(recover pos eq).1]

theorem disjoint (pos : 0 < c) (a : Gap i c) (b : Gap k c) : i = k := by
  obtain ⟨_,x⟩ := a
  obtain ⟨_,y⟩ := b
  exact (recover pos x).2.symm.trans (recover pos y).2

theorem first (i : Nat) : Gap i (2^i) :=
  ⟨i+1,by rw [Nat.pow_succ,Nat.mul_two]⟩

theorem floor (pos : 0 < c) (ok : Gap i c) : 2^i ≤ c := by
  obtain ⟨j,eq⟩ := ok
  have power := Nat.pow_le_pow_right (by decide : 0 < 2) (show i+1 ≤ j from jump pos eq)
  rw [Nat.pow_succ] at power;omega

end RCompress.Brotli.Common
