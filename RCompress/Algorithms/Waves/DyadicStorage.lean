import RCompress.Algorithms.Waves.LagAlphabet

namespace RCompress.LZ.Wave.Local.Code

variable {r j : Nat}

theorem active (ok : j+1 < r) : bits (2^r) j = r := by
  have rpos : 0 < r := by omega
  have cap : bound (2^r) j < 2^r := by
    have : 0 < 2^j := Nat.pow_pos (by decide)
    have : 0 < 2^r := Nat.pow_pos (by decide)
    rw [bound];omega
  have half : 2^(r-1) = 2^r-2^(r-1) := by
    have p := Nat.pow_succ 2 (r-1)
    rw [Nat.succ_eq_add_one,Nat.sub_add_cancel (show 1 ≤ r from rpos)] at p;omega
  have limit := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : j+1 ≤ r-1)
  rw [Nat.pow_succ] at limit
  have low : ¬ bound (2^r) j < 2^(r-1) := by rw [bound];omega
  rw [← width_iff] at low cap
  omega

theorem released (empty : r ≤ j+1) : bits (2^r) j = 0 ∧ horizon (2^r) j = 0 := by
  have hi := Nat.pow_le_pow_right (by decide : 0 < 2) empty
  have zero : bound (2^r) j = 0 := by
    rw [bound];rw [Nat.pow_succ] at hi;omega
  exact ⟨by simp [bits,zero],by rw [horizon,ite_eq_right (Nat.not_lt_of_ge hi)]⟩

def slots (w : Nat) : Nat → Nat
  | 0 => 0
  | d+1 => slots w d + horizon w d

def payload (w : Nat) : Nat → Nat
  | 0 => 0
  | d+1 => payload w d + bits w d * horizon w d

theorem slotCount (r : Nat) {d : Nat} (live : d ≤ r-1) :
    slots (2^r) d + (2^d-1) = d*(2^r-1) := by
  induction d with
  | zero => simp [slots]
  | succ d ih =>
    have le : 2^(d+1) < 2^r := (Nat.pow_lt_pow_iff_right (by decide)).mpr (by omega)
    have := ih (by omega)
    rw [slots,horizon,ite_eq_left le,Nat.succ_mul,Nat.pow_succ]
    rw [Nat.pow_succ] at le
    have : 0 < 2^d := Nat.pow_pos (by decide)
    omega

theorem noBitGain (r d : Nat) : payload (2^r) d = r * slots (2^r) d := by
  induction d with
  | zero => simp [payload,slots]
  | succ d ih =>
    rw [slots,payload,ih,Nat.mul_add]
    by_cases h : d+1 < r
    · rw [active h]
    · rw [(released (by omega : r ≤ d+1)).2];simp

theorem saturated (r d : Nat) (ok : r-1 ≤ d) :
    slots (2^r) d = slots (2^r) (r-1) := by
  induction d with
  | zero => rw [show r-1 = 0 by omega]
  | succ j ih =>
    by_cases eq : j+1 = r-1
    · rw [eq]
    rw [slots,(released (by omega : r ≤ j+1)).2,Nat.add_zero,ih (by omega)]

theorem closed (r d : Nat) (ok : r-1 ≤ d) :
    payload (2^r) d = r * ((r-1)*(2^r-1) - (2^(r-1)-1)) := by
  rw [noBitGain,saturated r d ok,← slotCount r (Nat.le_refl _),Nat.add_sub_cancel]

end RCompress.LZ.Wave.Local.Code
