import RCompress.Core.Fields

/-!
Finite State Entropy transition geometry for one symbol. Sort the symbol's
states in ascending order. Lower states receive intervals twice as wide
as higher ones, while the narrower intervals start at successor zero.
-/
namespace RCompress.Zstd.FSE

structure Interval where
  width : Nat
  base : Nat
  deriving DecidableEq, Repr, BEq, Inhabited

def Interval.Holds (band : Interval) (y : Nat) :=
  band.base ≤ y ∧ y < band.base + 2^band.width

instance (band : Interval) (y : Nat) : Decidable (band.Holds y) := by
  unfold Interval.Holds
  infer_instance

structure Split where
  wide : Nat
  narrow : Nat
  log : Nat
  deriving Repr, DecidableEq, Inhabited

namespace Split

def count (p : Split) := p.wide + p.narrow
def cut (p : Split) := p.narrow * 2^p.log
def total (p : Split) := p.cut + p.wide * 2^(p.log+1)

def span (p : Split) (i : Nat) : Interval :=
  if i < p.wide then ⟨p.log+1, p.cut + i*2^(p.log+1)⟩
  else ⟨p.log, (i - p.wide)*2^p.log⟩

/-- Constant arithmetic inverse. No search through the decoding cells. -/
def rank (p : Split) (y : Nat) :=
  if y < p.cut then p.wide + y / 2^p.log
  else (y - p.cut) / 2^(p.log+1)

variable {p : Split} {i y : Nat}

private theorem quotient_bounds (x k : Nat) :
    let c := 2^k
    (x / c) * c ≤ x ∧ x < (x / c) * c + c := by
  have lower := Nat.mul_div_le x (2^k)
  rw [Nat.mul_comm] at lower
  exact ⟨lower, Nat.lt_div_mul_add (Nat.two_pow_pos k)⟩

theorem rank_spec (ok : y < p.total) :
    p.rank y < p.count ∧ (p.span (p.rank y)).Holds y := by
  unfold rank
  split
  next low =>
    have lt : y / 2^p.log < p.narrow := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr low
    have tail := quotient_bounds y p.log
    rw [span, ite_eq_right (Nat.not_lt.mpr (Nat.le_add_right ..))]
    unfold count Interval.Holds
    simpa only [Nat.add_sub_cancel_left] using
      And.intro (Nat.add_lt_add_left lt p.wide) tail
  next high =>
    unfold total at ok
    have lt : (y-p.cut) / 2^(p.log+1) < p.wide :=
      (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr (by omega)
    have tail := quotient_bounds (y-p.cut) (p.log+1)
    rw [span, ite_eq_left lt]
    simp only [count, Interval.Holds]
    omega

theorem span_spec (valid : i < p.count) (ok : (p.span i).Holds y) :
    y < p.total ∧ p.rank y = i := by
  unfold span at ok
  unfold count at valid
  split at ok
  next wide =>
    simp only [Interval.Holds] at ok
    have bound := Nat.mul_le_mul_right (2^(p.log+1)) wide
    rw [Nat.succ_mul] at bound
    refine ⟨by unfold total; omega, ?_⟩
    rw [rank, ite_eq_right (by omega)]
    apply Nat.div_eq_of_lt_le
    · omega
    · rw [Nat.succ_mul]; omega
  next narrow =>
    simp only [Interval.Holds] at ok
    have bound := Nat.mul_le_mul_right (2^p.log) (show i - p.wide < p.narrow by omega)
    rw [Nat.succ_mul] at bound
    have lt : y < p.cut := by unfold cut; omega
    refine ⟨by unfold total; omega, ?_⟩
    have div : y / 2^p.log = i - p.wide :=
      Nat.div_eq_of_lt_le ok.1 (by rw [Nat.succ_mul]; exact ok.2)
    rw [rank, ite_eq_left lt, div]
    omega

theorem inverse (p : Split) (i y : Nat) :
    i < p.count ∧ (p.span i).Holds y ↔ y < p.total ∧ p.rank y = i := by
  constructor
  · rintro ⟨v,h⟩
    exact span_spec v h
  · rintro ⟨v,rfl⟩
    exact rank_spec v

/-- A strict upper power handles powers of two by allocating only wide
    intervals. A one-symbol RLE table is handled separately. -/
def normalized (log mass : Nat) : Split :=
  let k := mass.log2 + 1
  ⟨2^k - mass, 2*mass - 2^k, log - k⟩

theorem geometry {log mass : Nat} (pos : 0 < mass) (lt : mass < 2^log) :
    (normalized log mass).count = mass ∧ (normalized log mass).total = 2^log := by
  let k := mass.log2 + 1
  have kl : k ≤ log := (Nat.log2_lt (Nat.ne_of_gt pos)).mpr lt
  have high : mass < 2^k := Nat.lt_log2_self
  have low : 2^k ≤ 2*mass := by
    rw [show k = mass.log2+1 by rfl,Nat.pow_succ]
    have := Nat.log2_self_le (Nat.ne_of_gt pos)
    omega
  have shares : (2*mass - 2^k) + (2^k - mass) * 2 = 2^k := by omega
  constructor
  · change 2^k - mass + (2*mass - 2^k) = mass
    omega
  · change (2*mass - 2^k)*2^(log-k) + (2^k-mass)*2^(log-k+1) = 2^log
    rw [Nat.pow_succ 2 (log-k), Nat.mul_comm (2^(log-k)) 2, ← Nat.mul_assoc, ← Nat.add_mul,
      shares, Nat.mul_comm, Nat.pow_sub_mul_pow _ kl]

theorem normalized_inverse {log mass : Nat} (pos : 0 < mass) (lt : mass < 2^log)
    (i y : Nat) :
    let p := normalized log mass
    i < mass ∧ (p.span i).Holds y ↔ y < 2^log ∧ p.rank y = i := by
  obtain ⟨c,t⟩ := geometry pos lt
  simpa only [c,t] using inverse (normalized log mass) i y

end Split
end RCompress.Zstd.FSE
