import RCompress.Formats.Deflate.Tables

namespace RCompress.Deflate
open Wire

/-- Four disjoint numeric intervals from RFC 1951 §3.2.6. The table
    includes reserved leaves. A token reader must exclude them. -/
def FixedSymbol (s : Nat) (bits : Bits) : Prop :=
  (s ≤ 143 ∧ Prefix 8 (48 + s) bits) ∨
  (144 ≤ s ∧ s ≤ 255 ∧ Prefix 9 (400 + (s-144)) bits) ∨
  (256 ≤ s ∧ s ≤ 279 ∧ Prefix 7 (s-256) bits) ∨
  (280 ≤ s ∧ s ≤ 287 ∧ Prefix 8 (192 + (s-280)) bits)

variable {s : Nat} {bs rest : Bits}

theorem fixed_encoding : FixedSymbol s bs ↔ s < 288 ∧ bs = fixedWord s := by
  simp only [FixedSymbol, prefix_iff, fixedWord, symbolWidth, symbolCode]
  split <;> first | (split <;> first | (split <;> grind) | grind) | grind

/-- Decode by progressively widening the prefix. The long paths re-read
    bits in this baseline. The scalar ranges give an independent check
    on a future one-lookup implementation. -/
def fixedRead (bs : Bits) : Option (Nat × Bits) := do
  let (a, ra) ← readHigh 7 bs
  if a < 24 then return (256 + a, ra)
  let (b, rb) ← readHigh 8 bs
  if 48 ≤ b ∧ b < 192 then return (b - 48, rb)
  if 192 ≤ b ∧ b < 200 then return (b + 88, rb)
  let (c, rc) ← readHigh 9 bs
  if 400 ≤ c then return (c - 256, rc)
  none

theorem fixed_sound (got : fixedRead bs = some (s, rest)) :
    ∃ front, FixedSymbol s front ∧ bs = front ++ rest := by
  simp only [fixedRead, Option.bind_eq_bind, Option.bind_eq_some_iff,
    Option.pure_def, Prod.exists, readHigh_iff] at got
  obtain ⟨a, ra, ⟨ha, eq⟩, next⟩ := got
  by_cases small : a < 24
  · simp [small] at next
    obtain ⟨rfl, rfl⟩ := next
    refine ⟨_, Or.inr (.inr (.inl ⟨by omega, by omega, ?_⟩)), eq⟩
    exact prefix_iff.mpr (by simp [ha])
  simp only [small, ↓reduceIte, Option.bind_eq_some_iff, Prod.exists, readHigh_iff] at next
  obtain ⟨b, rb, ⟨hb, eq⟩, more⟩ := next
  by_cases lit : 48 ≤ b ∧ b < 192
  · simp [lit] at more
    obtain ⟨rfl, rfl⟩ := more
    refine ⟨_, Or.inl ⟨by omega, ?_⟩, eq⟩
    rw [Nat.add_sub_of_le lit.1]
    exact prefix_iff.mpr ⟨hb, rfl⟩
  by_cases len : 192 ≤ b ∧ b < 200
  · simp [lit, len] at more
    obtain ⟨rfl, rfl⟩ := more
    refine ⟨_, Or.inr (.inr (.inr ⟨by omega, by omega, ?_⟩)), eq⟩
    rw [show 192 + (b + 88 - 280) = b by omega]
    exact prefix_iff.mpr ⟨hb, rfl⟩
  simp only [lit, len, ↓reduceIte, Option.bind_eq_some_iff, Prod.exists, readHigh_iff] at more
  obtain ⟨c, rc, ⟨hc, eq⟩, last⟩ := more
  split at last
  next big =>
    simp only [Option.some.injEq, Prod.mk.injEq] at last
    obtain ⟨rfl, rfl⟩ := last
    refine ⟨_, Or.inr (.inl ⟨by omega, by omega, ?_⟩), eq⟩
    rw [show 400 + (c-256-144) = c by omega]
    exact prefix_iff.mpr ⟨hc, rfl⟩
  next => contradiction

theorem shorter {n x : Nat} (ok : x < 2^(n+1)) (tail : Bits) :
    ∃ r, readHigh n (high (n+1) x ++ tail) = some (x/2, r) := by
  rw [Nat.pow_succ] at ok
  rw [high, low, List.reverse_cons, List.append_assoc]
  exact ⟨_, readHigh_emit ((Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr ok) _⟩

theorem fixed_complete (ok : FixedSymbol s bs) (rest : Bits) :
    fixedRead (bs ++ rest) = some (s, rest) := by
  unfold FixedSymbol at ok
  simp only [prefix_iff] at ok
  rcases ok with ⟨small, fits, rfl⟩ | ⟨lo, hi, fits, rfl⟩ | ⟨lo, hi, fits, rfl⟩ |
    ⟨lo, hi, fits, rfl⟩
  · obtain ⟨r, h7⟩ := shorter fits rest
    have h8 := readHigh_emit fits rest
    simp [fixedRead, h7, h8, show ¬(48+s)/2 < 24 by omega, show 48+s < 192 by omega]
  · let x := 400 + (s-144)
    obtain ⟨r, h8⟩ := shorter fits rest
    obtain ⟨e, eq⟩ := readHigh_iff.mp h8
    obtain ⟨r', h7⟩ := shorter e r
    have h9 := readHigh_emit fits rest
    rw [eq] at h9 ⊢
    have h8' := readHigh_emit e r
    have a : ¬x/2/2 < 24 := by unfold x; omega
    have b : ¬x/2 < 192 := by unfold x; omega
    have c : ¬x/2 < 200 := by unfold x; omega
    have d : 400 ≤ x := by unfold x; omega
    unfold x at a b c d
    simp only [fixedRead, h7, Option.bind_eq_bind, Option.bind_some, a, ↓reduceIte,
      h8', b, c, and_false, h9, d, Option.pure_def]
    simp [show 400 + (s-144) - 256 = s by omega]
  · have h7 := readHigh_emit fits rest
    simp [fixedRead, h7, show s-256 < 24 by omega, Nat.add_sub_of_le lo]
  · obtain ⟨r, h7⟩ := shorter fits rest
    have h8 := readHigh_emit fits rest
    have a : ¬(192+(s-280))/2 < 24 := by omega
    have b : ¬192+(s-280) < 192 := by omega
    have c : 192+(s-280) < 200 := by omega
    simp [fixedRead, h7, h8, a, b, c]
    omega

theorem fixed_exact : Exact fixedRead FixedSymbol := by
  intro bs s rest
  constructor
  · exact fixed_sound
  · rintro ⟨front, ok, rfl⟩
    exact fixed_complete ok rest

theorem fixed_iff : fixedRead bs = some (s, rest) ↔ s < 288 ∧ bs = fixedWord s ++ rest := by
  rw [fixed_exact]
  simp only [fixed_encoding]
  constructor
  · rintro ⟨_, ⟨ok, rfl⟩, eq⟩
    exact ⟨ok, eq⟩
  · rintro ⟨ok, eq⟩
    exact ⟨_, ⟨ok, rfl⟩, eq⟩

end RCompress.Deflate
