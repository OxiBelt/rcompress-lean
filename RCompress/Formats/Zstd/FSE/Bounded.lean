import RCompress.Core.Fields

/-!
Truncated binary coding of an integer in [0,m], specialized to the
low-first packing of RFC 8878 §4.1.1. Prefixes below the threshold
consume one fewer bit, even if a following bit is available.
-/
namespace RCompress.Zstd.FSE
open Wire

def half (m : Nat) := 2^m.log2
def cutoff (m : Nat) := 2*half m - (m+1)

theorem thresholds {m : Nat} (pos : 0 < m) :
    half m ≤ m ∧ m < 2*half m ∧ cutoff m < half m ∧ cutoff m + m + 1 = 2*half m := by
  have lo : half m ≤ m := Nat.log2_self_le (by omega)
  have hi := Nat.lt_log2_self (n := m)
  rw [Nat.pow_succ] at hi
  unfold cutoff half at *
  omega

/-- Represent each short field by the shorter numeral, each long field
    by a full numeral, skipping the unused middle of the value range. -/
def BoundedField (m x : Nat) (bs : Bits) : Prop :=
  x ≤ m ∧
  ((x < cutoff m ∧ Field m.log2 x bs) ∨
   (cutoff m ≤ x ∧ x < half m ∧ Field m.log2 x (bs.take m.log2) ∧ bs.drop m.log2 = [false]) ∨
   (half m ≤ x ∧ Field m.log2 (x - half m + cutoff m) (bs.take m.log2) ∧
    bs.drop m.log2 = [true]))

def putBound (m x : Nat) : Bits :=
  if x < cutoff m then low m.log2 x
  else if x < half m then low m.log2 x ++ [false]
  else low m.log2 (x - half m + cutoff m) ++ [true]

def getBound (m : Nat) (bs : Bits) : Option (Nat × Bits) := do
  let (x, r) ← readLow m.log2 bs
  if x < cutoff m then some (x,r)
  else match r with
    | [] => none
    | false :: tail => some (x,tail)
    | true :: tail => some (x + half m - cutoff m,tail)

variable {m x : Nat} {bs rest : Bits}

private theorem field_tail {w y : Nat} {bit : Bool} :
    Field w y (bs.take w) ∧ bs.drop w = [bit] ↔ y < 2^w ∧ bs = low w y ++ [bit] := by
  rw [field_iff]
  constructor
  · rintro ⟨⟨lt,e⟩,r⟩
    exact ⟨lt,by rw [← e,← r,List.take_append_drop]⟩
  · rintro ⟨lt, rfl⟩
    exact ⟨⟨lt, by simp⟩,
      by simp⟩

theorem bounded_encoding (pos : 0 < m) :
    BoundedField m x bs ↔ x ≤ m ∧ bs = putBound m x := by
  have bounds := thresholds pos
  rw [BoundedField]
  simp only [↓field_tail, field_iff, ← show half m = 2^m.log2 from rfl]
  unfold putBound
  split
  · grind
  · split <;> grind

theorem getBound_emit (pos : 0 < m) (ok : x ≤ m) (rest : Bits) :
    getBound m (putBound m x ++ rest) = some (x,rest) := by
  have bounds := thresholds pos
  unfold putBound
  split
  next short =>
    have fit : x < 2^m.log2 := Nat.lt_trans short bounds.2.2.1
    simp [getBound,readLow_emit fit,short]
  next long =>
    split
    next lowCase =>
      have fit : x < 2^m.log2 := lowCase
      simp [getBound,readLow_emit fit,long]
    next highCase =>
      have fit : x - half m + cutoff m < half m := by omega
      have wide : ¬ x - half m + cutoff m < cutoff m := by omega
      have f : x - half m + cutoff m < 2^m.log2 := fit
      simp [getBound,readLow_emit f,wide]
      omega

theorem getBound_iff (pos : 0 < m) :
    getBound m bs = some (x,rest) ↔ x ≤ m ∧ bs = putBound m x ++ rest := by
  constructor
  · intro e
    obtain ⟨⟨j,r⟩,head,result⟩ := Option.bind_eq_some_iff.mp e
    obtain ⟨fit,rfl⟩ := readLow_iff.mp head
    change j < half m at fit
    have bounds := thresholds pos
    dsimp only at result
    split at result
    next short =>
      cases result
      exact ⟨by omega, by rw [putBound, ite_eq_left short]⟩
    next long =>
      cases r with
      | nil => contradiction
      | cons b tail =>
        cases b with
        | false =>
          cases result
          exact ⟨by omega, by rw [putBound,ite_eq_right long,ite_eq_left fit,List.append_assoc]; rfl⟩
        | true =>
          cases result
          have big : ¬j + half m - cutoff m < half m := by omega
          have more : ¬j + half m - cutoff m < cutoff m := by omega
          exact ⟨by omega, by rw [putBound,ite_eq_right more,ite_eq_right big,
            show j + half m - cutoff m - half m + cutoff m = j by omega,List.append_assoc]; rfl⟩
  · rintro ⟨ok,rfl⟩
    exact getBound_emit pos ok rest

theorem getBound_exact (pos : 0 < m) : Exact (getBound m) (BoundedField m) := by
  intro bs x r
  rw [getBound_iff pos]
  simp only [bounded_encoding pos]
  grind

end RCompress.Zstd.FSE
