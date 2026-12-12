import Init

/-!
Wire order is list order. Unsigned fields put their least significant
bit first. Prefix-code numerals are read most significant bit first.
Widths and values are mathematical naturals.
-/
namespace RCompress.Wire

abbrev Bits := List Bool

/-- Polynomial evaluation with the constant coefficient first. -/
def value : Bits → Nat
  | [] => 0
  | b :: bs => b.toNat + 2 * value bs

def Field (width x : Nat) (bs : Bits) : Prop :=
  bs.length = width ∧ value bs = x

def Prefix (width x : Nat) (bs : Bits) : Prop := Field width x bs.reverse

/-- Emit low bits. The inverse theorem explicitly requires the input to fit. -/
def low : Nat → Nat → Bits
  | 0, _ => []
  | w+1, x => decide (x % 2 = 1) :: low w (x / 2)

def high (w x : Nat) := (low w x).reverse

variable {w x : Nat} {bs rest : Bits}

@[simp] theorem low_length (w x : Nat) : (low w x).length = w := by
  induction w generalizing x <;> simp [low, *]

@[simp] theorem high_length (w x : Nat) : (high w x).length = w := by
  simp [high]

theorem value_bound (bs : Bits) : value bs < 2^bs.length := by
  induction bs with
  | nil => decide
  | cons b bs ih =>
    rw [value, List.length_cons, Nat.pow_succ]
    cases b <;> simp only [Bool.toNat_true, Bool.toNat_false] <;> omega

theorem value_low (ok : x < 2^w) : value (low w x) = x := by
  induction w generalizing x with
  | zero => rw [Nat.pow_zero] at ok; simp [low, value]; omega
  | succ w ih =>
    rw [Nat.pow_succ] at ok
    rw [low, value, ih ((Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr ok)]
    rcases Nat.mod_two_eq_zero_or_one x with h | h <;> simp [h] <;> omega

theorem low_value (bs : Bits) : low bs.length (value bs) = bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    rw [List.length_cons, value, low]
    have bit : decide ((b.toNat + 2 * value bs) % 2 = 1) = b := by
      cases b <;> simp
    have div : (b.toNat + 2 * value bs) / 2 = value bs := by
      cases b <;> simp only [Bool.toNat_true, Bool.toNat_false] <;> omega
    rw [bit, div, ih]

theorem field_iff : Field w x bs ↔ x < 2^w ∧ bs = low w x := by
  constructor
  · rintro ⟨rfl, rfl⟩
    exact ⟨value_bound _, (low_value _).symm⟩
  · rintro ⟨ok, rfl⟩
    exact ⟨low_length .., value_low ok⟩

theorem prefix_iff : Prefix w x bs ↔ x < 2^w ∧ bs = high w x := by
  rw [Prefix, field_iff, high]
  constructor
  · rintro ⟨ok, e⟩
    rw [← e, List.reverse_reverse]
    exact ⟨ok, rfl⟩
  · rintro ⟨ok, rfl⟩
    exact ⟨ok, List.reverse_reverse _⟩

/-- A reader is exact if it recognizes precisely the prefixes satisfying
    the independently supplied relation, preserving every trailing bit. -/
abbrev Reader (α : Type) := Bits → Option (α × Bits)

def Exact {α : Type} (r : Reader α) (spec : α → Bits → Prop) : Prop :=
  ∀ bs x rest, r bs = some (x,rest) ↔ ∃ front, spec x front ∧ bs = front ++ rest

def readWith (f : Bits → Nat) (w : Nat) (bs : Bits) : Option (Nat × Bits) :=
  let front := bs.take w
  if front.length = w then some (f front, bs.drop w) else none

def readLow := readWith value
def readHigh := readWith (fun bs => value bs.reverse)

theorem readWith_exact (f : Bits → Nat) (w : Nat) :
    Exact (readWith f w) (fun x front => front.length = w ∧ f front = x) := by
  intro bs x rest
  constructor
  · simp only [readWith]
    split
    next ok =>
      rintro eq
      cases eq
      exact ⟨_, ⟨ok, rfl⟩, (List.take_append_drop _ _).symm⟩
    next => simp
  · rintro ⟨front, ⟨rfl, rfl⟩, rfl⟩
    simp [readWith]

theorem readLow_exact (w : Nat) : Exact (readLow w) (Field w) := readWith_exact value w

theorem readHigh_exact (w : Nat) : Exact (readHigh w) (Prefix w) := by
  simpa only [readHigh, Exact, Prefix, Field, List.length_reverse] using
    readWith_exact (fun bs => value bs.reverse) w

theorem readLow_iff :
    readLow w bs = some (x,rest) ↔ x < 2^w ∧ bs = low w x ++ rest := by
  rw [readLow_exact]
  simp only [field_iff]
  constructor
  · rintro ⟨_, ⟨ok, rfl⟩, e⟩
    exact ⟨ok, e⟩
  · rintro ⟨ok, e⟩
    exact ⟨_, ⟨ok, rfl⟩, e⟩

theorem readHigh_iff :
    readHigh w bs = some (x,rest) ↔ x < 2^w ∧ bs = high w x ++ rest := by
  rw [readHigh_exact]
  simp only [prefix_iff]
  constructor
  · rintro ⟨_, ⟨ok, rfl⟩, e⟩
    exact ⟨ok, e⟩
  · rintro ⟨ok, e⟩
    exact ⟨_, ⟨ok, rfl⟩, e⟩

theorem readLow_emit (ok : x < 2^w) (rest : Bits) :
    readLow w (low w x ++ rest) = some (x, rest) :=
  readLow_iff.mpr ⟨ok, rfl⟩

theorem readHigh_emit (ok : x < 2^w) (rest : Bits) :
    readHigh w (high w x ++ rest) = some (x, rest) :=
  readHigh_iff.mpr ⟨ok, rfl⟩

end RCompress.Wire
