import RCompress.Formats.Zstd.Joint.PairedRises

namespace RCompress.Zstd.Joined.Stored

inductive Kind where
  | raw
  | constant
  | sequences
  deriving Repr, BEq, DecidableEq, Inhabited

namespace Kind

def meter : Kind → Meter
  | .raw => litMeter false
  | .constant => litMeter true
  | .sequences => seqMeter

def shape : Kind → Pair.Shape
  | .sequences => ⟨128,32512,by decide,by decide⟩
  | _ => ⟨32,4096,by decide,by decide⟩

def opening : Kind → Nat
  | .raw => 0
  | .constant => 8
  | .sequences => 33

def exceptional (h : Nat) : Kind → Bool
  | .raw => false
  | .constant => decide (32 ≤ h)
  | .sequences => decide (0 < h)

def code (k : Kind) (h n : Nat) : Option Nat :=
  if n = 0 ∧ k ≠ .raw then
    if k.exceptional h then none else some (min 1 h)
  else some (Pair.key k.shape h n)

def curve (k : Kind) (p : Nat) : Option Nat → Nat
  | none => k.meter.pay p - k.meter.pay 0
  | some j => Pair.signal k.shape j p

theorem fee (k : Kind) (n : Nat) :
    k.meter.pay n = 8 + ((if 1 ≤ n then k.opening else 0) + Pair.bill k.shape n) := by
  cases k <;> rfl

theorem gap (k : Kind) : 32 < k.shape.stop - k.shape.first := by cases k <;> decide

variable {k : Kind} {h n p j : Nat}

theorem special (hit : k.code h n = none) : n = 0 ∧ k.exceptional h := by
  unfold code at hit
  split at hit
  next eq =>
    split at hit
    next done => exact ⟨eq.1,done⟩
    contradiction
  contradiction

theorem limited (hit : k.code h n = some j) : j ≤ h := by
  unfold code at hit
  split at hit
  · split at hit
    · contradiction
    · cases hit;omega
  · cases hit;exact (Nat.le_min.mp (Pair.small ..)).1

theorem tiny (ok : p ≤ h) (small : k.exceptional h = false) (other : k ≠ .raw) :
    k.meter.pay p - k.meter.pay 0 = Pair.signal k.shape (min 1 h) p := by
  have wide := gap k
  by_cases z : p = 0
  · simp [z,Pair.signal,show ¬ k.shape.stop - k.shape.first < min 1 h by omega];omega
  have pos : 1 ≤ h := by omega
  rw [Nat.min_eq_left pos,fee,fee,Pair.signal]
  cases k with
  | raw => contradiction
  | sequences => simp [exceptional,show 0 < h by omega] at small
  | constant =>
    have pre : p < 32 := by simp [exceptional] at small;omega
    simp [shape,Pair.bill,opening,Nat.not_le.mpr pre,
      show ¬4096 ≤ p by omega,show 1 ≤ p by omega]

theorem reconstruct (k : Kind) (n : Nat) (ok : p ≤ h) :
    k.meter.pay (n+p) - k.meter.pay n = k.curve p (k.code h n) := by
  rw [code]
  split
  next atStart =>
    rw [atStart.1,Nat.zero_add]
    split
    · rfl
    next old => exact tiny ok (Bool.eq_false_iff.mpr old) atStart.2
  next rest =>
    have charge : (if 1 ≤ n+p then k.opening else 0) = (if 1 ≤ n then k.opening else 0) := by
      by_cases already : 1 ≤ n
      · simp [already,show 1 ≤ n+p by omega]
      · have eq : k = .raw := by
          by_cases raw : k = .raw
          · exact raw
          exact (rest ⟨by omega,raw⟩).elim
        simp [eq,opening]
    rw [fee,fee,charge,curve,← Pair.exact _ _ _ _ ok]
    omega

theorem distinct (active : k.exceptional h) (j : Nat) :
    ∃ p ≤ h, k.curve p (some j) < k.curve p none := by
  have wide := gap k
  have short (p : Nat) (hp : p ≤ 32) : k.curve p (some j) ≤ 8 := by
    rw [curve,Pair.signal]
    split <;> split <;> omega
  cases k with
  | raw => contradiction
  | constant =>
    exact ⟨32,of_decide_eq_true active,Nat.lt_of_le_of_lt (short 32 (Nat.le_refl _)) (by decide)⟩
  | sequences =>
    exact ⟨1,of_decide_eq_true active,Nat.lt_of_le_of_lt (short 1 (by decide)) (by decide)⟩

theorem classify (k : Kind) (h x y : Nat) :
    k.meter.Same x y h ↔ k.code h x = k.code h y := by
  have express (p : Nat) (le : p ≤ h) :
      k.meter.change x y p = k.meter.change x y 0 ↔
      k.curve p (k.code h x) = k.curve p (k.code h y) := by
    have := k.meter.ordered (Nat.le_add_right x p)
    have := k.meter.ordered (Nat.le_add_right y p)
    rw [← reconstruct k x le,← reconstruct k y le]
    simp only [Meter.change,Nat.add_zero]
    omega
  constructor
  · intro same
    have eq := fun p le => (express p le).mp (same p le)
    cases a : k.code h x with
    | none =>
      cases b : k.code h y with
      | none => rfl
      | some j =>
        obtain ⟨p,le,lt⟩ := distinct (special a).2 j
        rw [← b,← a,eq p le] at lt
        omega
    | some i =>
      cases b : k.code h y with
      | none =>
        obtain ⟨p,le,lt⟩ := distinct (special b).2 i
        rw [← a,← b,eq p le] at lt
        omega
      | some j =>
        apply congrArg some
        apply Pair.equal k.shape (limited a) (limited b)
        intro p le
        have := eq p le
        rw [a,b] at this
        exact this
  · intro eq p le
    apply (express p le).mpr
    rw [eq]

end Kind
end RCompress.Zstd.Joined.Stored
