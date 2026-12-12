import RCompress.Formats.Bands

namespace RCompress.Wire

/-- A codebook with an independent relation, two implementations and a
    progress guarantee. A singleton zero-bit code needs a different
    termination argument, as in Brotli. -/
structure Alphabet where
  shape : Nat → Bits → Prop
  active : Nat → Prop
  word : Nat → Bits
  parse : Reader Nat
  encoding : ∀ {x bs}, shape x bs ↔ active x ∧ bs = word x
  reading : Exact parse shape
  progress : ∀ {x}, active x → 0 < (word x).length

theorem Alphabet.parse_iff (a : Alphabet) {bs rest : Bits} {x : Nat} :
    a.parse bs = some (x, rest) ↔ a.active x ∧ bs = a.word x ++ rest := by
  rw [a.reading]
  constructor
  · rintro ⟨front, h, rfl⟩
    obtain ⟨ok, rfl⟩ := a.encoding.mp h
    exact ⟨ok, rfl⟩
  · rintro ⟨ok, rfl⟩
    exact ⟨_, a.encoding.mpr ⟨ok, rfl⟩, rfl⟩

theorem Alphabet.parse_word (a : Alphabet) {x : Nat} (ok : a.active x) (rest : Bits) :
    a.parse (a.word x ++ rest) = some (x, rest) :=
  a.parse_iff.mpr ⟨ok, rfl⟩

def uniform (w : Nat) (pos : 0 < w) : Alphabet where
  shape := Prefix w
  active := (· < 2^w)
  word := high w
  parse := readHigh w
  encoding := prefix_iff
  reading := readHigh_exact _
  progress := fun _ => by simpa using pos

/-- Table-driven semantics. Neither search nor parsing occurs in this
    definition. The last offset may be smaller than the field maximum. -/
def Band.Extra (table : List Band) (index x : Nat) (bs : Bits) : Prop :=
  ∃ b, table[index]? = some b ∧ b.base ≤ x ∧ x ≤ b.last ∧ Field b.width (x-b.base) bs

theorem Band.extra_iff {lo hi i x : Nat} {table : List Band} {bs : Bits}
    (ok : check lo hi table = true) :
    Extra table i x bs ↔ lo ≤ x ∧ x < hi ∧ i = find x table ∧ bs = tailBits table x := by
  constructor
  · rintro ⟨b, atIdx, small, big, f⟩
    obtain ⟨lower, upper, rfl⟩ := locate_back ok atIdx small big
    exact ⟨lower, upper, rfl, by rw [tailBits, selected_at atIdx]; exact (field_iff.mp f).2⟩
  · rintro ⟨lower, upper, rfl, rfl⟩
    obtain ⟨b, idx, small, big, fits⟩ := locate ok lower upper
    exact ⟨b, idx, small, big, field_iff.mpr ⟨fits, by rw [tailBits, selected_at idx]⟩⟩

end RCompress.Wire
